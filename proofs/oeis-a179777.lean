import OMAStatements.S_oeis_a179777

-- Problem: A179777, Antti Karttunen (2010), https://oeis.org/A179777
-- Credit: @TexanJimBo
-- Binary tree invariant for the fourth central column.
namespace A179777Proof

inductive Tree where
  | e : Tree
  | n : Tree → Tree → Tree
deriving DecidableEq, Repr

open Tree
abbrev tip := n e e

def present : Tree → Bool
  | e => false
  | n _ _ => true

def sz : Tree → ℕ
  | e => 0
  | n l r => 1 + sz l + sz r

def Q : Tree → List Bool
  | e => []
  | n l r => [present l, present r] ++ Q l ++ Q r

def P : Tree → List Bool
  | e => [false]
  | n l r => [true] ++ P l ++ P r

def B : Tree → List Bool
  | e => [false]
  | n l r => [true] ++ B r ++ B l

theorem qlen (t : Tree) : (Q t).length = 2 * sz t := by
  induction t with
  | e => rfl
  | n l r hl hr => simp [Q, sz, hl, hr]; omega

theorem blen (t : Tree) : (B t).length = 2 * sz t + 1 := by
  induction t with
  | e => rfl
  | n l r hl hr => simp [B, sz, hl, hr]; omega

-- The two components are the unary context of a tree and its L-transform.
def ops : Tree → (Tree → Tree) × Tree
  | e => (id, e)
  | n l r =>
    let ol := ops l
    let orr := ops r
    let z := match l with | e => tip | n _ _ => n e ol.2
    let c := match r with
      | e => fun t => n (ol.1 t) e
      | n _ _ => fun t => n orr.2 (ol.1 t)
    (c, orr.1 z)

def Z : Tree → Tree
  | e => tip
  | n l r => n e (ops (n l r)).2

def D (p q : Tree) : Tree := (ops p).1 (Z q)
def L (t : Tree) : Tree := (ops t).2
def R (t : Tree) : Tree := D t e
def F (t : Tree) : Tree := L (R t)

theorem d_ee : D e e = tip := rfl
theorem d_en (l r) : D e (n l r) = n e (D r l) := by cases l <;> rfl
theorem d_ne (l q) : D (n l e) q = n (D l q) e := rfl
theorem d_nn (l a b q) : D (n l (n a b)) q = n (D b a) (D l q) := by cases a <;> rfl
theorem l_n (l r) : L (n l r) = D r l := by cases l <;> rfl

theorem d_present (p q : Tree) : present (D p q) = true := by
  cases p with
  | e => cases q <;> simp [d_ee,d_en,present]
  | n l r => cases r <;> simp [d_ne,d_nn,present]

theorem d_node (p q : Tree) : ∃ x y, D p q = n x y := by
  have h := d_present p q
  cases hx : D p q with
  | e => simp [hx,present] at h
  | n x y => exact ⟨x,y,rfl⟩

theorem dq (p q : Tree) : Q (D p q) = B p ++ B q := by
  match p, q with
  | e, e => rfl
  | e, n l r =>
    rw [d_en]
    simp only [Q, B, d_present, dq r l, List.nil_append, List.append_assoc]
    rfl
  | n l e, q =>
    rw [d_ne]
    simp only [Q, B, d_present, dq l q, List.append_nil, List.append_assoc]
    rfl
  | n l (n a b), q =>
    rw [d_nn]
    simp only [Q, B, d_present, dq b a, dq l q, List.append_assoc]
    rfl
termination_by sizeOf p + sizeOf q
decreasing_by all_goals simp_wf <;> omega

theorem dsize (p q : Tree) : sz (D p q) = sz p + sz q + 1 := by
  have h := congrArg List.length (dq p q)
  simp only [qlen,List.length_append,blen] at h
  omega

theorem lsize (l r : Tree) : sz (L (n l r)) = sz (n l r) := by
  rw [l_n, dsize, sz]; omega

theorem rsize (t : Tree) : sz (R t) = sz t + 1 := by simp [R,dsize,sz]

theorem fsize (t : Tree) : sz (F t) = sz t + 1 := by
  obtain ⟨x,y,h⟩ := d_node t e
  have h' : R t = n x y := h
  rw [F,h',lsize,← h',rsize]

def shape (a b c : Tree) : Tree :=
  n e (n (n e (n (n (n a b) c) (n (n e tip) e))) e)

def hasShape : Tree → Bool
  | n e (n (n e (n (n (n _ _) _) (n (n e (n e e)) e))) e) => true
  | _ => false

theorem shape_iff (t : Tree) : hasShape t = true ↔ ∃ a b c, t = shape a b c := by
  constructor
  · intro h; unfold hasShape at h
    split at h
    · exact ⟨_,_,_,rfl⟩
    · contradiction
  · rintro ⟨a,b,c,rfl⟩; rfl

inductive Pat where
  | any | empty | node : Pat → Pat → Pat
deriving DecidableEq

inductive Fits : Pat → Tree → Prop where
  | any t : Fits .any t
  | empty : Fits .empty e
  | node : Fits x p → Fits y q → Fits (.node x y) (n p q)

def ad : Pat → Pat → Pat
  | .any, _ => .node .any .any
  | .empty, .any => .node .empty .any
  | .empty, .empty => .node .empty .empty
  | .empty, .node l r => .node .empty (ad r l)
  | .node _ .any, _ => .node (.node .any .any) .any
  | .node l .empty, q => .node (ad l q) .empty
  | .node l (.node a b), q => .node (ad b a) (ad l q)
termination_by p q => sizeOf p + sizeOf q
decreasing_by all_goals simp_wf <;> omega

theorem fitD (p q : Tree) : Fits (.node .any .any) (D p q) := by
  obtain ⟨x,y,h⟩ := d_node p q
  rw [h]; exact .node (.any _) (.any _)

theorem ad_sound {s t : Pat} {p q : Tree} (hp : Fits s p) (hq : Fits t q) :
    Fits (ad s t) (D p q) := by
  match s,t,hp,hq with
  | .any, _, .any _, _ => rw [ad]; exact fitD _ _
  | .empty, .any, .empty, .any q =>
    cases q with
    | e => rw [ad,d_ee]; exact .node .empty (.any _)
    | n l r => rw [ad,d_en]; exact .node .empty (.any _)
  | .empty, .empty, .empty, .empty =>
    rw [ad,d_ee]; exact .node .empty .empty
  | .empty, .node l r, .empty, .node hl hr =>
    rw [ad,d_en]; exact .node .empty (ad_sound hr hl)
  | .node _ .any, _, .node hl (.any r), _ =>
    cases r with
    | e => rw [ad,d_ne]; exact .node (fitD _ _) (.any _)
    | n a b => rw [ad,d_nn]; exact .node (fitD _ _) (.any _)
  | .node l .empty, _, .node hl .empty, h =>
    rw [ad,d_ne]; exact .node (ad_sound hl h) .empty
  | .node l (.node a b), _, .node hl (.node ha hb), h =>
    rw [ad,d_nn]; exact .node (ad_sound hb ha) (ad_sound hl h)
termination_by sizeOf s + sizeOf t
decreasing_by all_goals simp_wf <;> omega

def af (s : Pat) : Pat :=
  match ad s .empty with
  | .node l r => ad r l
  | _ => .any

theorem af_sound {s t} (h : Fits s t) : Fits (af s) (F t) := by
  have hr := ad_sound h Fits.empty
  change Fits (af s) (L (D t e))
  generalize ho : D t e = out at hr ⊢
  unfold af
  generalize he : ad s .empty = u at hr ⊢
  cases hr with
  | any => exact .any _
  | empty => exact .any _
  | node hl hr =>
    change Fits _ (L _)
    rw [l_n]
    exact ad_sound hr hl

def pat : Pat := .node .empty (.node (.node .empty
  (.node (.node (.node .any .any) .any)
    (.node (.node .empty (.node .empty .empty)) .empty))) .empty)

theorem fit_shape (a b c : Tree) : Fits pat (shape a b c) := by
  repeat constructor

theorem fit_implies_shape {t : Tree} (h : Fits pat t) : hasShape t = true := by
  unfold pat at h
  repeat' first | rfl | cases ‹Fits (.node _ _) _› | cases ‹Fits .empty _›

theorem shape_step {t : Tree} (h : hasShape t = true) : hasShape (F (F t)) = true := by
  obtain ⟨a,b,c,rfl⟩ := (shape_iff _).mp h
  have h' := af_sound (af_sound (fit_shape a b c))
  have cert : af (af pat) = pat := by decide +kernel
  rw [cert] at h'
  exact fit_implies_shape h'

-- A word is written most significant bit first. put appends it to a prefix.
def put (x : ℕ) : List Bool → ℕ
  | [] => x
  | b :: bs => put (2*x + b.toNat) bs

def value := put 0
def block (s : List Bool) : ℕ × ℕ := (value s, s.length)

theorem put_append (x : ℕ) (s u : List Bool) : put x (s++u) = put (put x s) u := by
  induction s generalizing x with
  | nil => rfl
  | cons b s h => exact h _

theorem put_pos {x : ℕ} (h : 0 < x) (s : List Bool) : 0 < put x s := by
  induction s generalizing x with
  | nil => exact h
  | cons b s ih => exact ih (by omega)

theorem put_formula (x : ℕ) (s : List Bool) : put x s = x*2^s.length + value s := by
  induction s generalizing x with
  | nil => simp [value,put]
  | cons b s ih =>
    simp only [value,put,List.length_cons,Nat.mul_zero,Nat.zero_add]
    change put (2*x+b.toNat) s = x*2^(s.length+1) + put b.toNat s
    rw [ih (2*x+b.toNat),ih b.toNat,pow_succ]
    ring

theorem value_lt (s : List Bool) : value s < 2^s.length := by
  induction s with
  | nil => decide
  | cons b s ih =>
    simp only [value,put,List.length_cons,Nat.mul_zero,Nat.zero_add]
    change put b.toNat s < 2^(s.length+1)
    rw [put_formula,pow_succ]
    cases b <;> simp at * <;> omega

theorem value_append (s u : List Bool) :
    value (s++u) = value s * 2^u.length + value u := by
  change put 0 (s++u) = _
  rw [put_append,put_formula]; rfl

-- The site uses stacks of pairs of a bit word and its width.
open OMA.S_oeis_a179777

private theorem b0 (i : ℕ) (hi : 0<i) (z : List (ℕ × ℕ)) :
    tbA057163Aux (2*i) z = tbA057163Aux i ((0,1)::z) := by
  have h : 2*i = (2*i-1)+1 := by omega
  conv_lhs => rw [h,tbA057163Aux.eq_def]
  simp only [show (2*i-1+1)%2=0 by omega, if_true, show (2*i-1+1)/2=i by omega]

private theorem b1 (i x xs y ys : ℕ) (z : List (ℕ × ℕ)) :
    tbA057163Aux (2*i+1) ((x,xs)::(y,ys)::z) =
      tbA057163Aux i ((2^(xs+ys) + y*2^xs + x,1+xs+ys)::z) := by
  rw [tbA057163Aux]
  simp only [show (2*i+1)%2≠0 by omega, if_false, show (2*i+1)/2=i by omega]

private theorem q0 (i : ℕ) (hi : 0<i) (z : List (ℕ × ℕ)) :
    tbA082356Aux (4*i) z = tbA082356Aux i ((4,3)::z) := by
  rw [tbA082356Aux.eq_def]
  simp only [show ¬(4*i≤2) by omega, if_false, show 4*i%4=0 by omega, show 4*i/4=i by omega]

private theorem q1 (i x xs : ℕ) (hi : 0<i) (z : List (ℕ × ℕ)) :
    tbA082356Aux (4*i+1) ((x,xs)::z) =
      tbA082356Aux i ((2^(1+xs)+x,2+xs)::z) := by
  rw [tbA082356Aux.eq_def]
  simp only [show ¬(4*i+1≤2) by omega, if_false, show (4*i+1)%4=1 by omega, show (4*i+1)/4=i by omega]

private theorem q2 (i x xs : ℕ) (hi : 0<i) (z : List (ℕ × ℕ)) :
    tbA082356Aux (4*i+2) ((x,xs)::z) =
      tbA082356Aux i ((2^(xs+1)+x*2, xs+2)::z) := by
  rw [tbA082356Aux.eq_def]
  simp only [show ¬(4*i+2≤2) by omega, if_false, show (4*i+2)%4=2 by omega, show (4*i+2)/4=i by omega]

private theorem q3 (i x xs y ys : ℕ) (hi : 0<i) (z : List (ℕ × ℕ)) :
    tbA082356Aux (4*i+3) ((x,xs)::(y,ys)::z) =
      tbA082356Aux i ((2^(xs+ys)+x*2^ys+y,1+xs+ys)::z) := by
  rw [tbA082356Aux.eq_def]
  simp only [show ¬(4*i+3≤2) by omega, if_false, show (4*i+3)%4=3 by omega, show (4*i+3)/4=i by omega]

theorem block_join (s u : List Bool) :
    block ([true] ++ s ++ u) =
      (2^(s.length+u.length) + value s * 2^u.length + value u, 1+s.length+u.length) := by
  apply Prod.ext
  · change value (([true]++s)++u) = _
    rw [value_append,value_append]
    have h : value [true] = 1 := rfl
    rw [h,pow_add]
    ring
  · simp [block,List.length_append,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

theorem brun (t : Tree) (x : ℕ) (hx : 0<x) (z : List (ℕ × ℕ)) :
    tbA057163Aux (put x (P t)) z = tbA057163Aux x (block (B t)::z) := by
  induction t generalizing x z with
  | e =>
    simpa [P,B,put,value,block] using b0 x hx z
  | n l r hl hr =>
    simp only [P,B,put_append]
    rw [hr _ (put_pos (put_pos hx _) _) _, hl _ (put_pos hx _) _]
    change tbA057163Aux (2*x+1) ((value (B l),(B l).length)::(value (B r),(B r).length)::z) = _
    rw [b1,block_join]
    congr 2 <;> simp [Nat.add_comm,Nat.add_assoc,Nat.add_left_comm]

def push (t : Tree) (z : List (ℕ × ℕ)) :=
  match t with
  | e => z
  | n _ _ => block (P t)::z

theorem qrun (t : Tree) (x : ℕ) (hx : 0<x) (z : List (ℕ × ℕ)) :
    tbA082356Aux (put x (Q t)) z = tbA082356Aux x (push t z) := by
  induction t generalizing x z with
  | e => rfl
  | n l r hl hr =>
    simp only [Q,put_append]
    rw [hr _ (put_pos (put_pos hx _) _) _,hl _ (put_pos hx _) _]
    cases l <;> cases r
    · simpa [present,put,push,P,value,block,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using q0 x hx z
    · rename_i a b
      let t := n a b
      change tbA082356Aux (2*(2*x)+1) (block (P t)::z) = _
      rw [show 2*(2*x)+1=4*x+1 by omega,q1 _ _ _ hx]
      change tbA082356Aux x (_::z) = tbA082356Aux x (block ([true]++[false]++P t)::z)
      rw [block_join]
      simp [block,value,put]
    · rename_i a b
      let t := n a b
      change tbA082356Aux (2*(2*x+1)) (block (P t)::z) = _
      rw [show 2*(2*x+1)=4*x+2 by omega,q2 _ _ _ hx]
      change tbA082356Aux x (_::z) = tbA082356Aux x (block ([true]++P t++[false])::z)
      rw [block_join]
      simp [block,value,put,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
      rw [show 2+(P t).length = 1+(1+(P t).length) by omega]
    · rename_i a b c d
      let l := n a b
      let r := n c d
      change tbA082356Aux (2*(2*x+1)+1) (block (P l)::block (P r)::z) = _
      rw [show 2*(2*x+1)+1=4*x+3 by omega,q3 _ _ _ _ _ hx]
      exact congrArg (tbA082356Aux x) (congrArg (· :: z) (block_join (P l) (P r)).symm)

theorem ptail (t : Tree) : ∃ s, P t = s ++ [false] := by
  induction t with
  | e => exact ⟨[], rfl⟩
  | n l r _ hr =>
    obtain ⟨s,h⟩:=hr
    exact ⟨[true]++P l++s, by simp only [P,h,List.append_assoc]⟩

theorem btail (t : Tree) : ∃ s, B t = s ++ [false] := by
  induction t with
  | e => exact ⟨[], rfl⟩
  | n l r hl _ =>
    obtain ⟨s,h⟩:=hl
    exact ⟨[true]++B r++s, by simp only [B,h,List.append_assoc]⟩

theorem qtail (l r : Tree) : ∃ s, Q (n l r) = s ++ [false,false] := by
  match l,r with
  | e,e => exact ⟨[],rfl⟩
  | n a b,e =>
    obtain ⟨s,h⟩:=qtail a b
    exact ⟨[true,false]++s,by rw [Q,h]; simp [present,Q,List.append_assoc]⟩
  | l,n a b =>
    obtain ⟨s,h⟩:=qtail a b
    exact ⟨[present l,true]++Q l++s,by rw [Q,h]; simp [present,List.append_assoc]⟩
termination_by sizeOf l + sizeOf r
decreasing_by all_goals simp_wf <;> omega

private theorem full_bin (l r : Tree) :
    tbA057163Aux (value (P (n l r))) [] = value (B (n l r)) / 2 := by
  change tbA057163Aux (put 1 (P l ++ P r)) [] = _
  rw [put_append,brun _ _ (put_pos (by decide : 0<1) _) _,brun _ _ (by decide : 0<1) _]
  change tbA057163Aux (2*0+1) ((value (B l),(B l).length)::(value (B r),(B r).length)::[]) = _
  rw [b1,tbA057163Aux.eq_def]
  change (2^((B l).length+(B r).length) + value (B r)*2^(B l).length + value (B l))/2 = _
  have hv := congrArg Prod.fst (block_join (B r) (B l))
  simp only [block,Prod.fst] at hv
  rw [B,hv,Nat.add_comm (B l).length (B r).length]

theorem mirror_parse (l r : Tree) :
    tbA057163 (value (P (n l r))/2) = value (B (n l r))/2 := by
  obtain ⟨rs,hrs⟩ := ptail r
  let v := put 1 (P l ++ rs)
  have hv : value (P (n l r)) = 2*v := by
    change put 1 (P l ++ P r) = _
    rw [hrs,← List.append_assoc,put_append]
    simp [put,v]
  have hpos : 0<v := put_pos (by decide : 0<1) _
  have hh := full_bin l r
  rw [hv,b0 _ hpos] at hh
  simpa [hv,tbA057163] using hh

def input (t : Tree) := put 1 (Q t) / 2

theorem zig_parse (l r : Tree) :
    tbA082356 (input (n l r)) = value (P (n l r))/2 := by
  obtain ⟨s,h⟩ := qtail l r
  let i := put 1 s
  have hi : 0<i := put_pos (by decide : 0<1) _
  have hp : put 1 (Q (n l r)) = 4*i := by
    rw [h,put_append]
    simp [put,i]; omega
  have hh := qrun (n l r) 1 (by decide) []
  rw [hp,q0 _ hi] at hh
  have hr : tbA082356Aux 1 (push (n l r) []) = value (P (n l r))/2 := by
    rw [tbA082356Aux.eq_def]; simp [push,block]
  rw [hr] at hh
  have hin : input (n l r) = 2*i := by unfold input; rw [hp]; omega
  simpa [hin,tbA082356,show 2*i ≠ 0 by omega] using hh

theorem wrapped (l r : Tree) :
    a079946 (value (B (n l r))/2) = put 1 (B (n l r)) := by
  obtain ⟨ls,hl⟩ := btail l
  let w := B r ++ ls
  have hb : B (n l r) = [true] ++ w ++ [false] := by
    simp [B,w,hl,List.append_assoc]
  have v1 : value (B (n l r))/2 = put 1 w := by
    rw [hb]; change put 0 (([true]++w)++[false])/2 = _
    rw [put_append]; simp [put_append,put]
  have hi := value_lt w
  have len : (Nat.digits 2 (put 1 w)).length = w.length + 1 := by
    have hlo : 2^w.length ≤ put 1 w := by rw [put_formula]; omega
    have hhi : put 1 w < 2^(w.length+1) := by rw [put_formula,pow_succ]; omega
    have a := (Nat.digits_length_le_iff (k:=w.length+1) (by decide : 1<2) (put 1 w)).mpr hhi
    have b : ¬(Nat.digits 2 (put 1 w)).length ≤ w.length := by
      intro h; exact (Nat.not_lt.mpr hlo) ((Nat.digits_length_le_iff (by decide : 1<2) _).mp h)
    omega
  have hp : put 1 (B (n l r)) = 2*put 3 w := by
    rw [hb,put_append 1 ([true]++w) [false],put_append 1 [true] w]
    rfl
  rw [a079946,v1,len,hp,put_formula 1 w,put_formula 3 w,pow_succ]; ring

theorem next_input (l r : Tree) :
    a079946 (tbA082358 (input (n l r))) = put 1 (B (n l r)) := by
  rw [tbA082358,zig_parse,mirror_parse,wrapped]

def row (l r : Tree) := input (n l r)

theorem next_row (t u : Tree) (ht : present t=true) (hu : present u=true) :
    a079946 (tbA082358 (row t u)) = row (L u) (R t) := by
  cases u with
  | e => contradiction
  | n l r =>
    change a079946 (tbA082358 (input (n t (n l r)))) = _
    rw [next_input]
    unfold row input
    rw [Q,l_n,R,d_present,d_present,dq,dq]
    simp only [B,List.append_assoc]
    rw [←List.append_assoc (B l) (B t) [false],←List.append_assoc (B r) (B l ++ B t) [false]]
    change put 7 (B r ++ (B l ++ B t)) = put 7 ((B r ++ (B l ++ B t)) ++ [false])/2
    rw [put_append 7 _ [false]]; simp [put]

def step (p : Tree × Tree) : Tree × Tree := (L p.2, R p.1)
def rows : ℕ → Tree × Tree
  | 0 => (n e tip,tip)
  | i+1 => step (rows i)

theorem present_L {t : Tree} (h : present t=true) : present (L t)=true := by
  cases t with
  | e => contradiction
  | n l r => rw [l_n,d_present]

theorem present_rows (i : ℕ) : present (rows i).1=true ∧ present (rows i).2=true := by
  induction i with
  | zero => decide
  | succ i h => exact ⟨present_L h.2, d_present _ _⟩

theorem as_row (i : ℕ) : a122245 (i+2) = row (rows i).1 (rows i).2 := by
  induction i with
  | zero => decide +kernel
  | succ i h =>
    change a079946 (tbA082358 (a122245 (i+2))) = _
    rw [h,next_row _ _ (present_rows i).1 (present_rows i).2]
    rfl

def orbit : ℕ → Tree
  | 0 => n e tip
  | j+1 => F (F (orbit j))

theorem quarter_left (j : ℕ) : (rows (4*j)).1 = orbit j := by
  induction j with
  | zero => rfl
  | succ j h =>
    rw [show 4*(j+1)=4*j+4 by omega]
    change F (F (rows (4*j)).1) = F (F (orbit j))
    rw [h]

theorem lsize_all (t : Tree) : sz (L t) = sz t := by cases t with
  | e => rfl
  | n l r => exact lsize l r

theorem quarter_right_size (j : ℕ) : sz (rows (4*j)).2 = 2*j+1 := by
  induction j with
  | zero => decide
  | succ j h =>
    rw [show 4*(j+1)=4*j+4 by omega]
    change sz (R (L (R (L (rows (4*j)).2)))) = _
    simp only [rsize,lsize_all,h]
    omega

def good (t : Tree) : Prop := put 7 (Q t) % 8 = 4
instance (t : Tree) : Decidable (good t) := inferInstanceAs (Decidable (_ % 8 = _))

theorem good_shape {t : Tree} (h : hasShape t=true) : good t := by
  obtain ⟨a,b,c,rfl⟩ := (shape_iff _).mp h
  let baseBits := [false,true,true,false,false,true,true,true] ++ Q (n (n a b) c)
  have hw : Q (shape a b c) = baseBits ++ [true,false,false,true,false,false] := by
    simp only [shape,Q,present,baseBits,tip,List.append_assoc,List.cons_append,List.nil_append,
      List.append_nil]
  unfold good; rw [hw,put_append]
  simp [put]; omega

theorem orbit_good (j : ℕ) (hj : 163 ≤ j) : good (orbit j) := by
  have h0 : good (orbit 163) := by decide +kernel
  have h1 : hasShape (orbit 164)=true := by decide +kernel
  rcases hj.eq_or_lt with he | he
  · simpa [←he] using h0
  · have aux : ∀ i, hasShape (orbit (164+i))=true := by
      intro i; induction i with
      | zero => exact h1
      | succ i ih => exact shape_step ih
    exact good_shape (by simpa [show 164+(j-164)=j by omega] using aux (j-164))

theorem center (j : ℕ) : a179775 (4*j+2) = (put 7 (Q (orbit j))/4)%2 := by
  let t := (rows (4*j)).1
  let u := (rows (4*j)).2
  have ht : present t=true := (present_rows (4*j)).1
  have hu : present u=true := (present_rows (4*j)).2
  have hw : (Q u).length=4*j+2 := by
    change (Q (rows (4*j)).2).length=_
    rw [qlen,quarter_right_size]; omega
  let x := put 7 (Q t ++ Q u)
  let y := put 7 (Q t)
  have hdiv : x / 2^(Q u).length=y := by
    dsimp [x,y]
    rw [put_append,put_formula,Nat.add_comm,Nat.add_mul_div_right _ _ (by positivity),
      Nat.div_eq_of_lt (value_lt _),Nat.zero_add]
  have harow : a122245 (4*j+2) = x/2 := by
    rw [as_row]
    change put 1 (Q (n t u))/2 = _
    rw [Q,ht,hu]
    rfl
  have hpow : 2*2^(4*j+2+1) = 2^(Q u).length*4 := by
    rw [hw,pow_succ]; ring
  change (a122245 (4*j+2)/2^(4*j+2+1))%2=_
  rw [harow,Nat.div_div_eq_div_mul,hpow,←Nat.div_div_eq_div_mul,hdiv,←quarter_left]

end A179777Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a179777.main := by
  intro k hk
  obtain ⟨j,rfl⟩ : ∃ j, k=j+1 := ⟨k-1,by omega⟩
  unfold OMA.S_oeis_a179777.a179776
  rw [show 4*(j+1)-2=4*j+2 by omega,A179777Proof.center]
  have hg := A179777Proof.orbit_good j (by omega)
  unfold A179777Proof.good at hg
  omega
