import OMAStatements.S_mo_401495
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Order.Hom.Basic
import Mathlib.Tactic.Push
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Order.Fin.Basic
import Mathlib.Order.Lattice.Nat

/-!
Finite tests for the dimension of products with a chain.
Target: https://lefttosolve.com/p/mo-401495
Source question: https://mathoverflow.net/questions/401495
The sufficient tied-coordinate construction specializes G. M. Bergman,
Some frustrating questions on dimensions of products of posets, Theorem 2.1,
https://arxiv.org/abs/2312.12615. The other lemmas below derive a finite
converse and settle all finite posets of order dimension at most two.
Credit: @TexanJimBo
-/

/-! A finite test for the chain-product dimension question MO 401495. -/
namespace OMA.R_mo_401495_R1

variable {P : Type*} [PartialOrder P]


private theorem digit_lt {a b m j k : ℕ} (hab : a < b) (hj : j < m) :
    a*m + j < b*m + k := by
  calc
    a*m + j < a*m + m := Nat.add_lt_add_left hj _
    _ = (a+1)*m := by simp [Nat.add_mul]
    _ ≤ b*m + k := (Nat.mul_le_mul_right m hab).trans (Nat.le_add_right _ _)

/-- The one-chain specialization of G. M. Bergman, Some frustrating questions on dimensions
of products of posets, Theorem 2.1 (arXiv:2312.12615). -/
theorem embed_of_stable {d : ℕ} (h : (∃ b : P ↪o (Fin d → ℕ), ∀ x y : P, x ≤ y → ∃ i, b x i = b y i)) (m : ℕ) :
    Nonempty ((P × Fin m) ↪o (Fin d → ℕ)) := by
  obtain ⟨b, htie⟩ := h
  let g (p : P × Fin m) (i : Fin d) := b p.1 i * m + p.2.val
  refine ⟨OrderEmbedding.ofMapLEIff g ?_⟩
  intro p q
  constructor
  · intro hg
    have hxy : p.1 ≤ q.1 := by
      apply b.le_iff_le.mp
      intro i
      by_contra! hbad
      exact (not_lt_of_ge (hg i)) (digit_lt hbad q.2.isLt)
    obtain ⟨i, h⟩ := htie p.1 q.1 hxy
    have hle := hg i
    change b p.1 i * m + p.2.val ≤ b q.1 i * m + q.2.val at hle
    rw [h] at hle
    exact ⟨hxy, Nat.le_of_add_le_add_left hle⟩
  · rintro ⟨hxy, hjk⟩ i
    exact Nat.add_le_add (Nat.mul_le_mul_right m (b.monotone hxy i)) hjk

/-- Starting heights mark finitely many cuts. Each point crosses each cut at most once. -/
theorem stable_of_long [Fintype P] {d l : ℕ}
    (hl : Fintype.card (Fin d × P × P) < l)
    (F : (P × Fin (l+1)) ↪o (Fin d → ℕ)) : (∃ b : P ↪o (Fin d → ℕ), ∀ x y : P, x ≤ y → ∃ i, b x i = b y i) := by
  classical
  let T := Fin d × P × P
  let crossed (z : T) (t : Fin l) :=
    F (z.2.1,t.castSucc) z.1 < F (z.2.2,0) z.1 ∧
    F (z.2.2,0) z.1 ≤ F (z.2.1,t.succ) z.1
  have once (z : T) {s t : Fin l} (hs : crossed z s) (ht : crossed z t) : s = t := by
    have ordered {a b : Fin l} (hab : a < b) : a.succ ≤ b.castSucc := by
      change a.val + 1 ≤ b.val
      exact hab
    rcases lt_trichotomy s t with h | h | h
    · have hh := F.monotone (show (z.2.1,s.succ) ≤ (z.2.1,t.castSucc) from ⟨le_rfl, ordered h⟩) z.1
      exact ((not_lt_of_ge (hs.2.trans hh)) ht.1).elim
    · exact h
    · have hh := F.monotone (show (z.2.1,t.succ) ≤ (z.2.1,s.castSucc) from ⟨le_rfl, ordered h⟩) z.1
      exact ((not_lt_of_ge (ht.2.trans hh)) hs.1).elim
  have clean : ∃ t : Fin l, ∀ z : T, ¬ crossed z t := by
    by_contra! every
    let ix (z : T) : Fin l := if h : ∃ t, crossed z t then h.choose else ⟨0, Nat.zero_lt_of_lt hl⟩
    have surj : Function.Surjective ix := by
      intro t
      obtain ⟨z,hz⟩ := every t
      refine ⟨z, ?_⟩
      have h : ∃ t, crossed z t := ⟨t,hz⟩
      simp only [ix, dif_pos h]
      exact once z h.choose_spec hz
    have hcard := Fintype.card_le_of_surjective ix surj
    simp only [Fintype.card_fin] at hcard
    exact (not_le_of_gt hl) hcard
  obtain ⟨t, ht⟩ := clean
  let cuts (i : Fin d) (v : ℕ) := (Finset.univ : Finset P).filter (fun p => F (p,0) i ≤ v)
  have cuts_mono (i : Fin d) {a b : ℕ} (h : a ≤ b) : cuts i a ⊆ cuts i b := by
    intro p hp
    simpa only [cuts, Finset.mem_filter, Finset.mem_univ, true_and] using
      (show F (p,0) i ≤ b from (Finset.mem_filter.mp hp).2.trans h)
  let rank (x : P) (i : Fin d) := (cuts i (F (x,t.castSucc) i)).card
  have same (x : P) (i : Fin d) :
      cuts i (F (x,t.succ) i) = cuts i (F (x,t.castSucc) i) := by
    apply Finset.Subset.antisymm
    · intro y hy
      simp only [cuts, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      by_contra! bad
      exact ht (i,x,y) ⟨bad,hy⟩
    · exact cuts_mono i (F.monotone (show (x,t.castSucc) ≤ (x,t.succ) from ⟨le_rfl, Nat.le_succ t.val⟩) i)
  have ranked (x y : P) : rank x ≤ rank y ↔ x ≤ y := by
    constructor
    · intro h
      by_contra hxy
      have notle : ¬ F (x,0) ≤ F (y,Fin.last l) :=
        fun he => hxy (F.le_iff_le.mp he).1
      change ¬ ∀ i, _ ≤ _ at notle
      push Not at notle
      obtain ⟨i, hi⟩ := notle
      have hx := F.monotone (show (x,0) ≤ (x,t.castSucc) from ⟨le_rfl, Fin.zero_le _⟩) i
      have hy := F.monotone (show (y,t.castSucc) ≤ (y,Fin.last l) from ⟨le_rfl, Fin.le_last _⟩) i
      have sep := lt_of_le_of_lt hy hi
      have inc := cuts_mono i (sep.le.trans hx)
      have strict : cuts i (F (y,t.castSucc) i) ⊂ cuts i (F (x,t.castSucc) i) := by
        refine ⟨inc, fun rev => ?_⟩
        have hmem : x ∈ cuts i (F (x,t.castSucc) i) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
        exact (not_le_of_gt sep) (Finset.mem_filter.mp (rev hmem)).2
      exact (not_lt_of_ge (h i)) (Finset.card_lt_card strict)
    · intro hxy i
      exact Finset.card_le_card (cuts_mono i (F.monotone
        (show (x,t.castSucc) ≤ (y,t.castSucc) from ⟨hxy,le_rfl⟩) i))
  refine ⟨OrderEmbedding.ofMapLEIff rank ranked, ?_⟩
  intro x y hxy
  have notle : ¬ F (x,t.succ) ≤ F (y,t.castSucc) := by
    intro he
    have bad := (F.le_iff_le.mp he).2
    exact (Nat.not_succ_le_self t.val) bad
  change ¬ ∀ i, _ ≤ _ at notle
  push Not at notle
  obtain ⟨i,hi⟩ := notle
  refine ⟨i, le_antisymm ((ranked x y).mpr hxy i) ?_⟩
  change (cuts i (F (y,t.castSucc) i)).card ≤ (cuts i (F (x,t.castSucc) i)).card
  rw [← same x i]
  exact Finset.card_le_card (cuts_mono i hi.le)

end OMA.R_mo_401495_R1

namespace OMA.R_mo_401495_R1

variable {P : Type*} [PartialOrder P] [Fintype P]

private lemma two_other (i j k : Fin 2) (hj : j ≠ i) (hk : k ≠ i) : j = k := by
  apply Fin.ext
  have hjv : j.val ≠ i.val := fun h => hj (Fin.ext h)
  have hkv : k.val ≠ i.val := fun h => hk (Fin.ext h)
  have hi := i.isLt
  have hjt := j.isLt
  have hkt := k.isLt
  omega

/-- Any two-coordinate representation of two layers can be made tied on all comparable pairs. -/
theorem stable_of_two (F : (P × Fin 2) ↪o (Fin 2 → ℕ)) : (∃ b : P ↪o (Fin 2 → ℕ), ∀ x y : P, x ≤ y → ∃ i, b x i = b y i) := by
  classical
  let a (x : P) := F (x,0)
  let c (x : P) := F (x,1)
  have aMono : Monotone a := fun _ _ h => F.monotone ⟨h,le_rfl⟩
  have cMono : Monotone c := fun _ _ h => F.monotone ⟨h,le_rfl⟩
  have ac (x : P) : a x ≤ c x := F.monotone ⟨le_rfl, (by decide : (0 : Fin 2) ≤ 1)⟩
  have sep {x y : P} (hn : ¬ x ≤ y) : ∃ i, c y i < a x i := by
    have h : ¬ F (x,0) ≤ F (y,1) := fun he => hn (F.le_iff_le.mp he).1
    change ¬ ∀ i, _ ≤ _ at h
    push Not at h
    exact h
  have back (x y : P) : ∃ i, a y i < c x i := by
    have h : ¬ F (x,1) ≤ F (y,0) := fun he => (by decide : ¬(1:Fin 2) ≤ 0) (F.le_iff_le.mp he).2
    change ¬ ∀ i, _ ≤ _ at h
    push Not at h
    exact h
  let meets (i : Fin 2) (x y : P) := a x i ≤ c y i ∧ a y i ≤ c x i
  have symm (i : Fin 2) (x y : P) (h : meets i x y) : meets i y x := ⟨h.2,h.1⟩
  have comparable (i : Fin 2) {x y : P} (h : meets i x y) : x ≤ y ∨ y ≤ x := by
    by_contra! hn
    obtain ⟨j,hj⟩ := sep hn.1
    obtain ⟨k,hk⟩ := sep hn.2
    have j_ne : j ≠ i := fun eq => (not_lt_of_ge h.1) (eq ▸ hj)
    have k_ne : k ≠ i := fun eq => (not_lt_of_ge h.2) (eq ▸ hk)
    have e := two_other i j k j_ne k_ne
    subst k
    exact (not_lt_of_ge (ac x j)) (hk.trans (lt_of_le_of_lt (ac y j) hj))
  have chain (i : Fin 2) {x y z : P} (hxy : x ≤ y) (hyz : y ≤ z)
      (h : meets i x y) (k : meets i y z) : meets i x z := by
    rcases hxy.eq_or_lt with e | ex
    · simpa [e] using k
    rcases hyz.eq_or_lt with e | ey
    · simpa [← e] using h
    obtain ⟨j,hj⟩ := sep ex.not_ge
    obtain ⟨l,hl⟩ := sep ey.not_ge
    have jn : j ≠ i := fun eq => (not_lt_of_ge h.2) (eq ▸ hj)
    have ln : l ≠ i := fun eq => (not_lt_of_ge k.2) (eq ▸ hl)
    have eql := two_other i j l jn ln
    subst l
    obtain ⟨v,hv⟩ := back x z
    have vi : v = i := by
      by_contra ne
      have eqv := two_other i v j ne jn
      subst v
      exact (not_lt_of_ge (hj.le.trans ((ac y j).trans hl.le))) hv
    subst v
    exact ⟨((aMono (hxy.trans hyz)) i).trans (ac z i),hv.le⟩
  have trans (i : Fin 2) {x y z : P} (h : meets i x y) (k : meets i y z) : meets i x z := by
    rcases comparable i h with xy | yx <;> rcases comparable i k with yz | zy
    · exact chain i xy yz h k
    · exact ⟨(aMono xy i).trans k.1, (aMono zy i).trans h.2⟩
    · exact ⟨h.1.trans (cMono yz i), k.2.trans (cMono yx i)⟩
    · exact symm i z x (chain i zy yx (symm i y z k) (symm i x y h))
  let earlier (x : P) (i : Fin 2) := (Finset.univ : Finset P).filter fun z => c z i < a x i
  let b (x : P) (i : Fin 2) := (earlier x i).card
  have earlier_le {x y : P} {i : Fin 2} (h : a x i ≤ a y i) : earlier x i ⊆ earlier y i := by
    intro z hz
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2.trans_le h⟩
  have ranks (x y : P) : b x ≤ b y ↔ x ≤ y := by
    constructor
    · intro hg
      by_contra hn
      obtain ⟨i,hi⟩ := sep hn
      have ss : earlier y i ⊂ earlier x i := by
        refine ⟨earlier_le ((ac y i).trans hi.le), fun rev => ?_⟩
        have hy : y ∈ earlier x i := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩
        exact (not_lt_of_ge (ac y i)) (Finset.mem_filter.mp (rev hy)).2
      exact (not_lt_of_ge (hg i)) (Finset.card_lt_card ss)
    · intro h i
      exact Finset.card_le_card (earlier_le (aMono h i))
  refine ⟨OrderEmbedding.ofMapLEIff b ranks, ?_⟩
  intro x y hxy
  obtain ⟨i,hi⟩ := back x y
  have h : meets i x y := ⟨(aMono hxy i).trans (ac y i),hi.le⟩
  refine ⟨i, le_antisymm ((ranks x y).mpr hxy i) (Finset.card_le_card ?_)⟩
  intro z hz
  have hzy := (Finset.mem_filter.mp hz).2
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, ?_⟩
  by_contra! bad
  have hxz : meets i x z :=
    ⟨bad, (ac z i).trans (hzy.le.trans h.2)⟩
  exact (not_lt_of_ge (trans i (symm i x y h) hxz).1) hzy

end OMA.R_mo_401495_R1

namespace OMA.R_mo_401495_R1

variable {P : Type} [PartialOrder P]

/-- A characteristic coordinate for each principal filter gives a finite representation. -/
private theorem exists_dimension (Q : Type) [PartialOrder Q] [Fintype Q] :
    {k : ℕ | Nonempty (Q ↪o (Fin k → ℕ))}.Nonempty := by
  classical
  let e := Fintype.equivFin Q
  let g (x : Q) (i : Fin (Fintype.card Q)) : ℕ := if e.symm i ≤ x then 1 else 0
  refine ⟨_, ⟨OrderEmbedding.ofMapLEIff g ?_⟩⟩
  intro x y
  constructor
  · intro h
    have hx := h (e x)
    by_contra hn
    simp [g, hn] at hx
  · intro h i
    by_cases hx : e.symm i ≤ x
    · simp [g, hx, hx.trans h]
    · simp [g, hx]

private theorem optimal (Q : Type) [PartialOrder Q] [Fintype Q] :
    Nonempty (Q ↪o (Fin (OMA.S_mo_401495.orderDim Q) → ℕ)) :=
  Nat.sInf_mem (exists_dimension Q)

private theorem add_coordinate {d : ℕ} (e : P ↪o (Fin d → ℕ)) (m : ℕ) :
    Nonempty ((P × Fin m) ↪o (Fin (d+1) → ℕ)) := by
  let g (u : P × Fin m) : Fin (d+1) → ℕ := Fin.cases u.2.val (e u.1)
  refine ⟨OrderEmbedding.ofMapLEIff g ?_⟩
  intro p q
  constructor
  · intro h
    exact ⟨e.le_iff_le.mp (fun i => h i.succ), h 0⟩
  · rintro ⟨hxy,hjk⟩
    exact Fin.cases hjk (fun i => e.monotone hxy i)

private theorem subsingleton_of_line (F : (P × Fin 2) ↪o (Fin 1 → ℕ)) : Subsingleton P := by
  have all (x y : P) : x ≤ y := by
    rcases le_total (F (x,0) 0) (F (y,1) 0) with h | h
    · exact (F.le_iff_le.mp (fun i => by simpa only [Fin.eq_zero i] using h)).1
    · have bad := F.le_iff_le.mp (show F (y,1) ≤ F (x,0) from fun i => by
        simpa only [Fin.eq_zero i] using h)
      exact ((by decide : ¬(1 : Fin 2) ≤ 0) bad.2).elim
  exact ⟨fun x y => le_antisymm (all x y) (all y x)⟩

end OMA.R_mo_401495_R1

namespace OMA.R_mo_401495_R1

/-- The dimension-three case after excluding posets with a two-coordinate representation. -/
def H1 : Prop := ∀ (P : Type) [PartialOrder P] [Fintype P],
  ¬ Nonempty (P ↪o (Fin 2 → ℕ)) →
  Nonempty ((P × Fin 2) ↪o (Fin 3 → ℕ)) →
  Nonempty ((P × Fin (3 * Fintype.card P ^ 2 + 2)) ↪o (Fin 3 → ℕ))

/-- Higher-dimensional two-layer representations need only be extended to one explicit length. -/
def H2 : Prop := ∀ (P : Type) [PartialOrder P] [Fintype P] (d : ℕ), 4 ≤ d →
  ¬ Nonempty (P ↪o (Fin (d-1) → ℕ)) →
  Nonempty ((P × Fin 2) ↪o (Fin d → ℕ)) →
  Nonempty ((P × Fin (d * Fintype.card P ^ 2 + 2)) ↪o (Fin d → ℕ))


theorem all_lengths (P : Type) [PartialOrder P] [Fintype P]
    (higher : ∀ k : ℕ, 3 ≤ k → ¬ Nonempty (P ↪o (Fin (k-1) → ℕ)) →
      Nonempty ((P × Fin 2) ↪o (Fin k → ℕ)) →
      Nonempty ((P × Fin (k * Fintype.card P ^ 2 + 2)) ↪o (Fin k → ℕ)))
    (d m : ℕ) (F : (P × Fin 2) ↪o (Fin d → ℕ)) :
    Nonempty ((P × Fin m) ↪o (Fin d → ℕ)) := by
  classical
  cases d with
  | zero =>
    have empty (x : P) : False := by
      have bad := F.le_iff_le.mp (show F (x,1) ≤ F (x,0) from fun i => Fin.elim0 i)
      exact (by decide : ¬ (1 : Fin 2) ≤ 0) bad.2
    exact ⟨OrderEmbedding.ofMapLEIff (fun x _ => (empty x.1).elim) (fun x _ => (empty x.1).elim)⟩
  | succ d =>
    by_cases small : Nonempty (P ↪o (Fin d → ℕ))
    · exact add_coordinate small.some m
    cases d with
    | zero =>
      let _ : Subsingleton P := subsingleton_of_line F
      let b : P ↪o (Fin 1 → ℕ) := OrderEmbedding.ofMapLEIff (fun _ _ => 0)
        (fun x y => ⟨fun _ => (Subsingleton.elim x y).le, fun _ _ => le_rfl⟩)
      exact embed_of_stable ⟨b, fun _ _ _ => ⟨0,rfl⟩⟩ m
    | succ d =>
      cases d with
      | zero => exact embed_of_stable (stable_of_two F) m
      | succ d =>
        let k := d+3
        have longer : Nonempty ((P × Fin (k * Fintype.card P ^ 2 + 2)) ↪o (Fin k → ℕ)) := by
          exact higher k (by dsimp [k]; omega) small ⟨F⟩
        have bound : Fintype.card (Fin k × P × P) < k * Fintype.card P ^ 2 + 1 := by
          simp [Fintype.card_prod, pow_two]
        exact embed_of_stable (stable_of_long bound longer.some) m

private theorem dimension_eq_two (P : Type) [PartialOrder P] [Fintype P]
    (higher : ∀ k : ℕ, 3 ≤ k → ¬ Nonempty (P ↪o (Fin (k-1) → ℕ)) →
      Nonempty ((P × Fin 2) ↪o (Fin k → ℕ)) →
      Nonempty ((P × Fin (k * Fintype.card P ^ 2 + 2)) ↪o (Fin k → ℕ)))
    (m : ℕ) (hm : 2 ≤ m) :
    OMA.S_mo_401495.orderDim (P × Fin m) = OMA.S_mo_401495.orderDim (P × Fin 2) := by
  apply le_antisymm
  · apply Nat.sInf_le
    exact all_lengths P higher _ m (optimal (P × Fin 2)).some
  · let f : (P × Fin 2) ↪o (P × Fin m) := OrderEmbedding.ofMapLEIff
      (fun p => (p.1, Fin.castLE hm p.2)) (fun _ _ => Iff.rfl)
    apply Nat.sInf_le
    exact ⟨f.trans (optimal (P × Fin m)).some⟩

/-- Every poset admitting a two-coordinate representation satisfies the chain-length conjecture. -/
theorem dimension_two_case (P : Type) [PartialOrder P] [Fintype P] (E : P ↪o (Fin 2 → ℕ))
    (m n : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n) :
    OMA.S_mo_401495.orderDim (P × Fin m) = OMA.S_mo_401495.orderDim (P × Fin n) := by
  have one (s : ℕ) (hs : 2 ≤ s) := dimension_eq_two P (fun k hk impossible _ => by
    apply False.elim
    apply impossible
    let pad (p : P) (i : Fin (k-1)) := if h : i.val < 2 then E p ⟨i.val,h⟩ else 0
    refine ⟨OrderEmbedding.ofMapLEIff pad ?_⟩
    intro x y
    constructor
    · intro h
      apply E.le_iff_le.mp
      intro i
      have hi := h (i.castLE (show 2 ≤ k-1 by omega))
      simpa only [pad, Fin.val_castLE, dif_pos i.isLt] using hi
    · intro h i
      dsimp only [pad]
      split <;> first | exact E.monotone h _ | exact le_rfl) s hs
  exact (one m hm).trans (one n hn).symm

theorem main : H1 → H2 → type_of% @OMA.S_mo_401495.main := by
  intro h₁ h₂ P _ _ m n hm hmn
  have atLength (k : ℕ) (hk : 2 ≤ k) := dimension_eq_two P (fun d hd hp hF => by
    by_cases eq : d = 3
    · subst d
      exact h₁ P hp hF
    · exact h₂ P d (by omega) hp hF) k hk
  exact (atLength m hm).trans (atLength n (by omega)).symm

end OMA.R_mo_401495_R1
