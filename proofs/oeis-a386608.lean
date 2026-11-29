import OMAStatements.S_oeis_a386608

/-!
Each part contains a contiguous band whose length is at least the square
root of the input. A band that stays on one side has length
(2^(m+1)-1)(d+q/d)/2 for n=2^m q and an odd divisor d of q. If it reaches
the center, symmetry supplies the band for the smaller of d and q/d.
At the square of an odd prime power, that central band is a maximal run of
ones whose length is the prime-power root.

The width-count and leg-length lemmas adapt the accepted A240062 proof
(PR #70297, @xor2k) and the interval count from A357581 (PR #108577).
Höft's Solutions to conjectures, Theorem 3, relates the area of an SRS part
to averages of corresponding divisor sums. Here the inequalities follow
directly from the interval counts and the registered width list.
https://oeis.org/A237270/a237270_4.pdf

License: Apache-2.0, as in the repository LICENSE and NOTICE.
-/

/- Width and leg-length arguments adapted from the accepted A240062 proof,
   PR #70297 (@xor2k), and the interval count used in A357581, PR #108577. -/

namespace OMA.A240062Proof

open OMA.S_oeis_a386608

/-! ### Part 1: 2-adic factorization, `srsRowLen`, and positive leg lengths -/

lemma exists_two_pow_mul_odd (k : ℕ) (hk : 1 ≤ k) :
    ∃ m q : ℕ, Odd q ∧ k = 2 ^ m * q := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hev : k % 2 = 0
    · rcases ih (k / 2) (by omega) (by omega) with ⟨m, q, hq, hEq⟩
      refine ⟨m + 1, q, hq, ?_⟩
      rw [pow_succ', mul_assoc, ← hEq]
      omega
    · exact ⟨0, k, ⟨k / 2, by omega⟩, by simp⟩

private lemma two_pow_mul_odd_inj {a b q1 q2 : ℕ} (h1 : Odd q1) (h2 : Odd q2)
    (heq : 2 ^ a * q1 = 2 ^ b * q2) : a = b ∧ q1 = q2 := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => simpa using heq
    | succ b' =>
      rw [pow_zero, one_mul, pow_succ', mul_assoc] at heq
      rcases h1 with ⟨t, rfl⟩; omega
  | succ a' ih =>
    cases b with
    | zero =>
      rw [pow_zero, one_mul, pow_succ', mul_assoc] at heq
      rcases h2 with ⟨t, rfl⟩; omega
    | succ b' =>
      rw [pow_succ', pow_succ', mul_assoc, mul_assoc] at heq
      rcases ih (b := b') (by omega) with ⟨hab, hq⟩
      exact ⟨by omega, hq⟩

lemma srsRowLen_spec {j : ℕ} (hj : 1 ≤ j) :
    1 ≤ srsRowLen j ∧ srsRowLen j * (srsRowLen j + 1) ≤ 2 * j ∧
    2 * j < (srsRowLen j + 1) * (srsRowLen j + 2) := by
  unfold srsRowLen
  set s := Nat.sqrt (8 * j + 1)
  have hs1 : s * s ≤ 8 * j + 1 := Nat.sqrt_le (8 * j + 1)
  have hs2 : 8 * j + 1 < (s + 1) * (s + 1) := Nat.lt_succ_sqrt (8 * j + 1)
  have hs3 : 3 ≤ s := by
    by_contra h
    have : s ≤ 2 := by omega
    nlinarith only [hs2, hj, this]
  set c := (s - 1) / 2
  have hc1 : 1 ≤ c := by omega
  have hsc1 : 2 * c + 1 ≤ s := by omega
  have hsc2 : s ≤ 2 * c + 2 := by omega
  refine ⟨hc1, ?_, ?_⟩
  · nlinarith only [hs1, hsc1]
  · nlinarith only [hs2, hsc2]

lemma srsRowLen_eq_of {j c : ℕ} (hj : 1 ≤ j)
    (h1 : c * (c + 1) ≤ 2 * j) (h2 : 2 * j < (c + 1) * (c + 2)) :
    srsRowLen j = c := by
  rcases srsRowLen_spec hj with ⟨_, ha, hb⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have : (srsRowLen j + 1) * (srsRowLen j + 2) ≤ c * (c + 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    omega
  · have : (c + 1) * (c + 2) ≤ srsRowLen j * (srsRowLen j + 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    omega

lemma srsLegTail_one {j : ℕ} (hj : 1 ≤ j) : srsLegTail j 1 = j := by
  unfold srsLegTail
  have h : 1 ≤ 1 ∧ 1 * (1 + 1) ≤ 2 * j := by omega
  simp only [h, and_self, ↓reduceIte]
  omega

lemma srsLegTail_succ_rowLen {j : ℕ} (hj : 1 ≤ j) :
    srsLegTail j (srsRowLen j + 1) = 0 := by
  rcases srsRowLen_spec hj with ⟨_, _, hlt⟩
  unfold srsLegTail
  have hnot : ¬ (1 ≤ srsRowLen j + 1 ∧ (srsRowLen j + 1) * (srsRowLen j + 1 + 1) ≤ 2 * j) := by
    rw [show srsRowLen j + 1 + 1 = srsRowLen j + 2 by omega]
    omega
  rw [if_neg hnot]

lemma srsLegTail_pos {j k : ℕ} (hj : 1 ≤ j) (hk1 : 1 ≤ k) (hkc : k ≤ srsRowLen j) :
    1 ≤ srsLegTail j k := by
  rcases srsRowLen_spec hj with ⟨_, hle, _⟩
  have hkle : k * (k + 1) ≤ 2 * j :=
    le_trans (Nat.mul_le_mul hkc (by omega)) hle
  unfold srsLegTail
  simp only [hk1, hkle, and_self, ↓reduceIte]
  have hnum : 2 * k ≤ 2 * (j + 1) - k * (k + 1) + 2 * k - 1 := by omega
  exact (Nat.le_div_iff_mul_le (by omega : 0 < 2 * k)).mpr (by omega)

lemma srsLegTail_strict_anti {j k : ℕ} (hj : 1 ≤ j) (hk1 : 1 ≤ k) (hkc : k < srsRowLen j) :
    srsLegTail j (k + 1) < srsLegTail j k := by
  rcases srsRowLen_spec hj with ⟨_, hle, _⟩
  have hkle1 : k * (k + 1) ≤ 2 * j :=
    le_trans (Nat.mul_le_mul (by omega) (by omega)) hle
  have hkle2 : (k + 1) * (k + 1 + 1) ≤ 2 * j :=
    le_trans (Nat.mul_le_mul (by omega) (by omega)) hle
  unfold srsLegTail
  simp only [hk1, hkle1, show 1 ≤ k + 1 by omega, hkle2, and_self, ↓reduceIte]
  set A := 2 * (j + 1) - k * (k + 1)
  set A' := 2 * (j + 1) - (k + 1) * (k + 1 + 1)
  have hA' : A' + 2 * (k + 1) = A := by
    have hdiff : (k + 1) * (k + 1 + 1) = k * (k + 1) + 2 * (k + 1) := by ring
    dsimp only [A, A']
    omega
  have hA2 : 2 ≤ A := by omega
  set q' := (A' + 2 * (k + 1) - 1) / (2 * (k + 1))
  have hq'_mul : q' * (2 * (k + 1)) ≤ A' + 2 * (k + 1) - 1 :=
    Nat.div_mul_le_self _ _
  have hstep : (q' + 1) * (2 * k) ≤ A + 2 * k - 1 := by
    have h1 : q' * (2 * k) * (k + 1) ≤ (A - 1) * k := by
      have : q' * (2 * k) * (k + 1) = q' * (2 * (k + 1)) * k := by ring
      rw [this]
      have h2 : A' + 2 * (k + 1) - 1 = A - 1 := by omega
      rw [h2] at hq'_mul
      exact Nat.mul_le_mul_right k hq'_mul
    have h2 : (A - 1) * k < (A - 1) * (k + 1) := by
      have hA1 : 1 ≤ A - 1 := by omega
      nlinarith only [hA1]
    have h3 : q' * (2 * k) < A - 1 := by nlinarith only [h1, h2]
    have h4 : (q' + 1) * (2 * k) = q' * (2 * k) + 2 * k := by ring
    omega
  have hdiv := (Nat.le_div_iff_mul_le (by omega : 0 < 2 * k)).mpr hstep
  omega

lemma srsLegTail_sub_pos {j k : ℕ} (hj : 1 ≤ j) (hk1 : 1 ≤ k) (hkc : k ≤ srsRowLen j) :
    1 ≤ srsLegTail j k - srsLegTail j (k + 1) := by
  by_cases hlt : k < srsRowLen j
  · have := srsLegTail_strict_anti hj hk1 hlt; omega
  · have heq : k = srsRowLen j := by omega
    subst heq
    rw [srsLegTail_succ_rowLen hj]
    have := srsLegTail_pos hj hk1 le_rfl
    omega

lemma srsWidthsHalf_len {j : ℕ} (hj : 1 ≤ j) :
    (srsWidthsHalf j).length = j := by
  unfold srsWidthsHalf
  rw [List.length_flatten, List.map_map]
  have htel : ∀ n, n ≤ srsRowLen j →
      ((List.range n).map fun idx =>
        (List.replicate (srsLegTail j (idx + 1) - srsLegTail j (idx + 1 + 1))
          (srsLegWidth j (idx + 1))).length).sum =
      srsLegTail j 1 - srsLegTail j (n + 1) := by
    intro n hn
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih (by omega)]
      simp only [List.map_singleton, List.sum_singleton, List.length_replicate]
      have hmono1 : srsLegTail j (n + 1 + 1) ≤ srsLegTail j (n + 1) := by
        have := srsLegTail_sub_pos hj (by omega) hn
        omega
      have hmono2 : srsLegTail j (n + 1) ≤ srsLegTail j 1 := by
        clear ih hmono1
        induction n with
        | zero => exact le_rfl
        | succ m ihm =>
          have h1 := srsLegTail_strict_anti hj (by omega) (by omega : m + 1 < srsRowLen j)
          exact le_trans (le_of_lt h1) (ihm (by omega))
      omega
  simp only [Function.comp_def]
  rw [htel (srsRowLen j) le_rfl, srsLegTail_one hj, srsLegTail_succ_rowLen hj, Nat.sub_zero]


/-! ### Part 2: Exact formula for `srsLegWidth` and center-meeting equivalence -/

private lemma a237048_odd {j m q i : ℕ} (hq : Odd q) (hj : j = 2 ^ m * q) (hi_odd : i % 2 = 1) :
    a237048 j i = if i ∣ q then 1 else 0 := by
  unfold a237048
  simp only [hi_odd, ↓reduceIte]
  have hiff : i ∣ j ↔ i ∣ q := by
    rw [hj]
    constructor
    · intro hdvd
      have hcop : Nat.Coprime i (2 ^ m) :=
        Nat.Coprime.pow_right m (Nat.coprime_two_right.mpr ⟨i / 2, by omega⟩)
      exact hcop.dvd_of_dvd_mul_left hdvd
    · exact fun hdvd => dvd_mul_of_dvd_right hdvd (2 ^ m)
  by_cases h : i ∣ q
  · simp [h, hiff.mpr h]
  · simp [h, mt hiff.mp h]

private lemma a237048_even {j m q i : ℕ} (hq : Odd q) (hj : j = 2 ^ m * q)
    (hi1 : 1 ≤ i) (hi_even : i % 2 = 0) (hi_le : i ≤ 2 * j) :
    a237048 j i = if (2 ^ (m + 1) ∣ i ∧ (i / 2 ^ (m + 1)) ∣ q) then 1 else 0 := by
  unfold a237048
  simp only [show ¬ (i % 2 = 1) by omega, ↓reduceIte]
  have hiff : i ∣ (j - i / 2) ↔ 2 ^ (m + 1) ∣ i ∧ (i / 2 ^ (m + 1)) ∣ q := by
    set B := 2 ^ (m + 1)
    have hB_pos : 0 < B := Nat.pos_of_ne_zero (by positivity)
    constructor
    · intro hdvd
      set r := i / 2
      have hir : i = 2 * r := by omega
      have hr1 : 1 ≤ r := by omega
      have hrj : r ≤ j := by omega
      rcases hdvd with ⟨u, hu⟩
      have hjeq : j = r * (2 * u + 1) := by
        have h1 : j - r = 2 * r * u := by change j - r = i * u at hu; rw [hir] at hu; exact hu
        have h2 : r * (2 * u + 1) = 2 * r * u + r := by ring
        omega
      rcases exists_two_pow_mul_odd r hr1 with ⟨a, d, hd_odd, hr_eq⟩
      have hprod_odd : Odd (d * (2 * u + 1)) := Odd.mul hd_odd ⟨u, rfl⟩
      have hcomb : 2 ^ m * q = 2 ^ a * (d * (2 * u + 1)) := by
        rw [← hj, hjeq, hr_eq]; ring
      rcases two_pow_mul_odd_inj hq hprod_odd hcomb with ⟨hma, hqeq⟩
      have hi_eq : i = B * d := by rw [hir, hr_eq, ← hma]; dsimp only [B]; rw [pow_succ']; ring
      refine ⟨⟨d, hi_eq⟩, ?_⟩
      rw [hi_eq, Nat.mul_div_right d hB_pos]
      exact ⟨2 * u + 1, hqeq⟩
    · rintro ⟨⟨d, hi_eq⟩, hdvd⟩
      rw [hi_eq, Nat.mul_div_right d hB_pos] at hdvd
      rcases hdvd with ⟨t, ht⟩
      have ht_odd : Odd t := by
        rcases hq with ⟨s, hs⟩
        refine ⟨t / 2, ?_⟩
        by_contra hne
        have hev : t % 2 = 0 := by omega
        have : (d * t) % 2 = 0 := by rw [Nat.mul_mod, hev, mul_zero, Nat.zero_mod]
        omega
      rcases ht_odd with ⟨u, rfl⟩
      refine ⟨u, ?_⟩
      have hdiv2 : i / 2 = 2 ^ m * d := by
        rw [hi_eq]; dsimp only [B]; rw [pow_succ', mul_assoc]; omega
      rw [hdiv2, hj, ht, hi_eq]
      dsimp only [B]
      have hcalc : 2 ^ m * (d * (2 * u + 1)) = 2 ^ m * d + 2 ^ (m + 1) * d * u := by
        rw [pow_succ']; ring
      omega
  by_cases h : 2 ^ (m + 1) ∣ i ∧ (i / 2 ^ (m + 1)) ∣ q
  · simp [h, hiff.mpr h]
  · simp [h, mt hiff.mp h]

lemma srsLegWidth_eq_card_sub {j m q k : ℕ} (hq : Odd q) (hj : j = 2 ^ m * q)
    (hk : k ≤ 2 * j) :
    srsLegWidth j k =
      ((q.divisors.filter (· ≤ k)).card : ℤ) -
      ((q.divisors.filter (fun e => 2 ^ (m + 1) * e ≤ k)).card : ℤ) := by
  have hq0 : q ≠ 0 := by rcases hq with ⟨t, rfl⟩; omega
  set B := 2 ^ (m + 1)
  have hB2 : 2 ≤ B := by
    have : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
    dsimp only [B]; rw [pow_succ']; omega
  have hBeven : B % 2 = 0 := by dsimp only [B]; rw [pow_succ']; omega
  unfold srsLegWidth
  -- Split Icc 1 k into odd and even indices
  have hsplit : ∑ i ∈ Finset.Icc 1 k, (if i % 2 = 1 then a237048 j i else -a237048 j i) =
      (∑ i ∈ (Finset.Icc 1 k).filter (fun i => i % 2 = 1), a237048 j i) -
      (∑ i ∈ (Finset.Icc 1 k).filter (fun i => i % 2 = 0), a237048 j i) := by
    have hdisj : Disjoint ((Finset.Icc 1 k).filter (fun i => i % 2 = 1))
        ((Finset.Icc 1 k).filter (fun i => i % 2 = 0)) := by
      rw [Finset.disjoint_filter]; intro x _ h1 h2; omega
    have hunion : (Finset.Icc 1 k).filter (fun i => i % 2 = 1) ∪
        (Finset.Icc 1 k).filter (fun i => i % 2 = 0) = Finset.Icc 1 k := by
      ext x
      simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h
        by_cases h1 : x % 2 = 1
        · exact Or.inl ⟨h, h1⟩
        · exact Or.inr ⟨h, by omega⟩
    calc ∑ i ∈ Finset.Icc 1 k, (if i % 2 = 1 then a237048 j i else -a237048 j i)
        = ∑ i ∈ (Finset.Icc 1 k).filter (fun i => i % 2 = 1) ∪
            (Finset.Icc 1 k).filter (fun i => i % 2 = 0),
            (if i % 2 = 1 then a237048 j i else -a237048 j i) := by rw [hunion]
      _ = (∑ i ∈ (Finset.Icc 1 k).filter (fun i => i % 2 = 1),
            (if i % 2 = 1 then a237048 j i else -a237048 j i)) +
          (∑ i ∈ (Finset.Icc 1 k).filter (fun i => i % 2 = 0),
            (if i % 2 = 1 then a237048 j i else -a237048 j i)) := Finset.sum_union hdisj
      _ = (∑ i ∈ (Finset.Icc 1 k).filter (fun i => i % 2 = 1), a237048 j i) -
          (∑ i ∈ (Finset.Icc 1 k).filter (fun i => i % 2 = 0), a237048 j i) := by
          rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
          congr 1
          · refine Finset.sum_congr rfl fun i hi => ?_
            rw [Finset.mem_filter] at hi; simp [hi.2]
          · refine Finset.sum_congr rfl fun i hi => ?_
            rw [Finset.mem_filter] at hi; simp [show ¬ (i % 2 = 1) by omega]
  rw [hsplit]
  congr 1
  · -- Odd sum = (q.divisors.filter (· ≤ k)).card
    have h1 : ∑ i ∈ (Finset.Icc 1 k).filter (fun i => i % 2 = 1), a237048 j i =
        ∑ i ∈ (Finset.Icc 1 k).filter (fun i => i % 2 = 1), if i ∣ q then (1 : ℤ) else 0 := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_filter] at hi
      exact a237048_odd hq hj hi.2
    rw [h1, Finset.sum_boole]
    congr 2
    ext d
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨⟨_, hle⟩, _⟩, hdvd⟩
      exact ⟨⟨hdvd, hq0⟩, hle⟩
    · rintro ⟨⟨hdvd, _⟩, hle⟩
      have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hdvd (by omega)
      have hdodd : d % 2 = 1 := by
        rcases hdvd with ⟨t, ht⟩
        rcases hq with ⟨u, hu⟩
        by_contra h
        have h2 : d % 2 = 0 := by omega
        have : (d * t) % 2 = 0 := by rw [Nat.mul_mod, h2, zero_mul, Nat.zero_mod]
        omega
      exact ⟨⟨⟨hd1, hle⟩, hdodd⟩, hdvd⟩
  · -- Even sum = (q.divisors.filter (fun e => B * e ≤ k)).card
    have h1 : ∑ i ∈ (Finset.Icc 1 k).filter (fun i => i % 2 = 0), a237048 j i =
        ∑ i ∈ (Finset.Icc 1 k).filter (fun i => i % 2 = 0),
          if (B ∣ i ∧ (i / B) ∣ q) then (1 : ℤ) else 0 := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_filter, Finset.mem_Icc] at hi
      exact a237048_even hq hj hi.1.1 hi.2 (by omega)
    rw [h1, Finset.sum_boole]
    congr 1
    symm
    refine Finset.card_bij (fun e _ => B * e) ?_ ?_ ?_
    · intro e he
      simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc] at he ⊢
      have he1 : 1 ≤ e := Nat.pos_of_dvd_of_pos he.1.1 (by omega)
      have hBe_even : (B * e) % 2 = 0 := by rw [Nat.mul_mod, hBeven, zero_mul, Nat.zero_mod]
      refine ⟨⟨⟨by nlinarith only [hB2, he1], he.2⟩, hBe_even⟩, ⟨e, rfl⟩, ?_⟩
      rw [Nat.mul_div_right e (by omega)]
      exact he.1.1
    · intro e1 _ e2 _ hEq
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < B) hEq
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors] at hi ⊢
      refine ⟨i / B, ⟨⟨hi.2.2, hq0⟩, ?_⟩, Nat.mul_div_cancel' hi.2.1⟩
      rw [Nat.mul_div_cancel' hi.2.1]
      exact hi.1.1.2

private lemma srsLegWidth_nonneg {j k : ℕ} (hj : 1 ≤ j) (hk : k ≤ 2 * j) :
    0 ≤ srsLegWidth j k := by
  rcases exists_two_pow_mul_odd j hj with ⟨m, q, hq, hjeq⟩
  rw [srsLegWidth_eq_card_sub hq hjeq hk]
  have hsub : q.divisors.filter (fun e => 2 ^ (m + 1) * e ≤ k) ⊆ q.divisors.filter (· ≤ k) := by
    intro e he
    simp only [Finset.mem_filter] at he ⊢
    have hB2 : 2 ≤ 2 ^ (m + 1) := by
      have : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
      rw [pow_succ']; omega
    exact ⟨he.1, by nlinarith only [hB2, he.2]⟩
  have hle := Finset.card_le_card hsub
  omega

private lemma srsLegWidth_eq_zero_iff {j m q k : ℕ} (hq : Odd q) (hj : j = 2 ^ m * q)
    (hk : k ≤ 2 * j) :
    srsLegWidth j k = 0 ↔ ∀ d ∈ q.divisors, d ≤ k → 2 ^ (m + 1) * d ≤ k := by
  rw [srsLegWidth_eq_card_sub hq hj hk]
  set S1 := q.divisors.filter (fun e => 2 ^ (m + 1) * e ≤ k)
  set S2 := q.divisors.filter (· ≤ k)
  have hsub : S1 ⊆ S2 := by
    intro e he
    simp only [S1, S2, Finset.mem_filter] at he ⊢
    have hB2 : 2 ≤ 2 ^ (m + 1) := by
      have : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
      rw [pow_succ']; omega
    exact ⟨he.1, by nlinarith only [hB2, he.2]⟩
  constructor
  · intro h0 d hd hdk
    have hcard : S1.card = S2.card := by omega
    have heq : S1 = S2 := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
    have hmem : d ∈ S1 := by rw [heq]; exact Finset.mem_filter.mpr ⟨hd, hdk⟩
    exact (Finset.mem_filter.mp hmem).2
  · intro hall
    have heq : S1 = S2 := by
      ext d
      simp only [S1, S2, Finset.mem_filter]
      constructor
      · intro h; exact ⟨h.1, (Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr h))).2⟩
      · intro h; exact ⟨h.1, hall d h.1 h.2⟩
    rw [heq, sub_self]


/-! ### Part 3: `srsNumParts j = numTwoDenseSublists j` (Andrews-Mercer / Hoft theorem) -/

end OMA.A240062Proof

namespace OMA.A357581Transfer
open Finset OMA.S_oeis_a386608 OMA.A240062Proof

theorem width_as_count {j m q k : ℕ} (hq : Odd q) (hj : j = 2^m*q) (hk : k ≤ 2*j) :
    srsLegWidth j k = ((q.divisors.filter fun d => d ≤ k ∧ k < 2^(m+1)*d).card : ℤ) := by
  let B := 2^(m+1)
  let entered := q.divisors.filter (· ≤ k)
  let exited := q.divisors.filter (fun d => B*d ≤ k)
  have Bpos : 0 < B := by dsimp [B]; positivity
  have sub : exited ⊆ entered := by
    intro d hd
    obtain ⟨hmem,hk'⟩ := Finset.mem_filter.mp hd
    have hdle : d ≤ B*d := by nlinarith
    exact Finset.mem_filter.mpr ⟨hmem,hdle.trans hk'⟩
  have eq : entered \ exited = q.divisors.filter (fun d => d ≤ k ∧ k < B*d) := by
    ext d
    simp only [Finset.mem_sdiff, Finset.mem_filter, entered, exited]
    by_cases dv : d ∈ q.divisors <;> simp [dv, not_le]
  rw [srsLegWidth_eq_card_sub hq hj hk, ← eq, Finset.card_sdiff_of_subset sub,
    Nat.cast_sub (Finset.card_le_card sub)]

end OMA.A357581Transfer

namespace OMA.A386608
open OMA.S_oeis_a386608 OMA.A240062Proof OMA.A357581Transfer

def prefixWidths (j n : ℕ) : List ℤ :=
  ((List.range n).map fun i =>
    List.replicate (srsLegTail j (i+1)-srsLegTail j (i+2)) (srsLegWidth j (i+1))).flatten

lemma prefix_succ (j i : ℕ) :
    prefixWidths j (i+1) = prefixWidths j i ++
      List.replicate (srsLegTail j (i+1)-srsLegTail j (i+2)) (srsLegWidth j (i+1)) := by
  simp [prefixWidths,List.range_succ]

def boundary (j k : ℕ) : ℕ := j - srsLegTail j k

lemma tail_le {j : ℕ} (hj : 1 ≤ j) : ∀ {k : ℕ}, k ≤ srsRowLen j + 1 → srsLegTail j k ≤ j := by
  intro k hk
  induction k with
  | zero => simp [srsLegTail]
  | succ k ih =>
    cases k with
    | zero => exact (srsLegTail_one hj).le
    | succ k =>
      by_cases h : k + 1 < srsRowLen j
      · exact (srsLegTail_strict_anti hj (by omega) h).le.trans (ih (by omega))
      · have he : k + 1 + 1 = srsRowLen j + 1 := by omega
        rw [he, srsLegTail_succ_rowLen hj]
        exact Nat.zero_le _

lemma prefix_length {j : ℕ} (hj : 1 ≤ j) : ∀ n ≤ srsRowLen j,
    (prefixWidths j n).length = boundary j (n+1) := by
  intro n hn
  induction n with
  | zero => simp [prefixWidths, boundary, srsLegTail_one hj]
  | succ n ih =>
    rw [prefix_succ, List.length_append, List.length_replicate, ih (by omega)]
    unfold boundary
    have hle : srsLegTail j (n+2) ≤ srsLegTail j (n+1) := by
      by_cases h : n+1 < srsRowLen j
      · exact (srsLegTail_strict_anti hj (by omega) h).le
      · rw [show n+2=srsRowLen j+1 by omega, srsLegTail_succ_rowLen hj]
        exact Nat.zero_le _
    have htail := tail_le hj (k := n+1) (by omega)
    change j - srsLegTail j (n+1) + (srsLegTail j (n+1)-srsLegTail j (n+2)) = j - srsLegTail j (n+2)
    omega

lemma prefix_length_mono (j : ℕ) : Monotone (fun n => (prefixWidths j n).length) := by
  apply monotone_nat_of_le_succ
  intro n
  simp only [prefix_succ, List.length_append]
  omega

lemma boundary_mono {j a b : ℕ} (hj : 1 ≤ j) (ha : 1 ≤ a) (hab : a ≤ b)
    (hb : b ≤ srsRowLen j + 1) : boundary j a ≤ boundary j b := by
  have ha' := prefix_length hj (a-1) (by omega)
  have hb' := prefix_length hj (b-1) (by omega)
  rw [show a-1+1=a by omega] at ha'
  rw [show b-1+1=b by omega] at hb'
  rw [← ha', ← hb']
  exact prefix_length_mono j (by omega)

lemma prefix_locate {j : ℕ} (hj : 1 ≤ j) : ∀ n ≤ srsRowLen j,
    ∀ t < (prefixWidths j n).length,
      ∃ i, 1 ≤ i ∧ i ≤ n ∧ boundary j i ≤ t ∧ t < boundary j (i+1) ∧
        (prefixWidths j n)[t]? = some (srsLegWidth j i) := by
  intro n hn
  induction n with
  | zero => simp [prefixWidths]
  | succ n ih =>
    intro t ht
    have len := prefix_length hj n (by omega)
    have len' := prefix_length hj (n+1) hn
    by_cases h : t < (prefixWidths j n).length
    · obtain ⟨i,hi,hic,hl,hu,hw⟩ := ih (by omega) t h
      exact ⟨i,hi,by omega,hl,hu,by rw [prefix_succ, List.getElem?_append_left h, hw]⟩
    · refine ⟨n+1,by omega,by omega,by omega,by omega,?_⟩
      rw [prefix_succ, List.getElem?_append_right (by omega)]
      apply List.getElem?_replicate_of_lt
      rw [prefix_succ, List.length_append, List.length_replicate] at ht
      omega

lemma half_locate {j t : ℕ} (hj : 1 ≤ j) (ht : t < j) :
    ∃ i, 1 ≤ i ∧ i ≤ srsRowLen j ∧ boundary j i ≤ t ∧ t < boundary j (i+1) ∧
      (srsWidthsHalf j)[t]? = some (srsLegWidth j i) := by
  change ∃ i, 1 ≤ i ∧ i ≤ srsRowLen j ∧ boundary j i ≤ t ∧ t < boundary j (i+1) ∧
      (prefixWidths j (srsRowLen j))[t]? = some (srsLegWidth j i)
  exact prefix_locate hj _ le_rfl _ (show t < (srsWidthsHalf j).length by rwa [srsWidthsHalf_len hj])

lemma band_locate {j d e t : ℕ} (hj : 1 ≤ j) (hd : 1 ≤ d) (hde : d ≤ e) (he : e ≤ srsRowLen j + 1)
    (hl : boundary j d ≤ t) (hu : t < boundary j e) :
    ∃ i, d ≤ i ∧ i < e ∧ 1 ≤ i ∧ i ≤ srsRowLen j ∧
      (srsWidthsHalf j)[t]? = some (srsLegWidth j i) := by
  have ht : t < j := hu.trans_le (Nat.sub_le _ _)
  obtain ⟨i,hi,hic,hl',hu',hw⟩ := half_locate hj ht
  refine ⟨i,?_,?_,hi,hic,hw⟩
  · by_contra! h
    exact (not_lt_of_ge ((boundary_mono hj (by omega) (by omega : i+1 ≤ d) (by omega)).trans hl)) hu'
  · by_contra! h
    exact (not_lt_of_ge ((boundary_mono hj (by omega) h (by omega)).trans hl')) hu

lemma full_length {j : ℕ} (hj : 1 ≤ j) : (srsWidthsFull j).length = 2*j-1 := by
  simp [srsWidthsFull, List.length_tail, srsWidthsHalf_len hj]
  omega

lemma full_left {j t : ℕ} (hj : 1 ≤ j) (ht : t < j) :
    (srsWidthsFull j)[t]? = (srsWidthsHalf j)[t]? := by
  rw [srsWidthsFull, List.getElem?_append_left (by simpa only [srsWidthsHalf_len hj] using ht)]

lemma full_right {j t : ℕ} (hj : 1 ≤ j) (ht : j ≤ t) (hu : t < 2*j-1) :
    (srsWidthsFull j)[t]? = (srsWidthsHalf j)[2*j-2-t]? := by
  rw [srsWidthsFull, List.getElem?_append_right (by simpa only [srsWidthsHalf_len hj] using ht),
    srsWidthsHalf_len hj, List.getElem?_tail, List.getElem?_reverse (by simp [srsWidthsHalf_len hj]; omega),
    srsWidthsHalf_len hj]
  congr 1
  omega

lemma full_mirror {j t : ℕ} (hj : 1 ≤ j) (ht : t < 2*j-1) :
    (srsWidthsFull j)[2*j-2-t]? = (srsWidthsFull j)[t]? := by
  by_cases h : t+1 < j
  · rw [full_right hj (by omega) (by omega), full_left hj (by omega)]
    congr 1
    omega
  · by_cases he : t+1 = j
    · rw [show 2*j-2-t = t by omega]
    · rw [full_left hj (by omega), full_right hj (by omega) ht]

end OMA.A386608

namespace OMA.A386608
open OMA.S_oeis_a386608 OMA.A240062Proof OMA.A357581Transfer

lemma row_bound {j k : ℕ} (hj : 1 ≤ j) (hk : k ≤ srsRowLen j) : k * (k + 1) ≤ 2*j :=
  (Nat.mul_le_mul hk (by omega)).trans (srsRowLen_spec hj).2.1

lemma row_le_twice {j : ℕ} (hj : 1 ≤ j) : srsRowLen j ≤ 2*j := by
  have h := (srsRowLen_spec hj).2.1
  exact (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans h

lemma tail_exact {j k l : ℕ} (hk : 1 ≤ k) (he : 2*j = k*(k+1+2*l)) :
    srsLegTail j k = l+1 := by
  have hkl : k*(k+1) ≤ 2*j := by
    rw [he]
    exact Nat.mul_le_mul_left _ (by omega)
  have he' : 2*(j+1) = k*(k+1) + 2*k*l + 2 := by linarith only [he]
  unfold srsLegTail
  rw [if_pos ⟨hk,hkl⟩, he']
  have hr : k*(k+1) + 2*k*l + 2 - k*(k+1) + 2*k - 1 = (l+1)*(2*k)+1 := by
    rw [show k*(k+1)+2*k*l+2 = k*(k+1)+(2*k*l+2) by ring, Nat.add_sub_cancel_left]
    have e : (l+1)*(2*k) = 2*k*l + 2*k := by ring
    omega
  rw [hr, mul_comm (l+1) (2*k), Nat.mul_add_div (by omega : 0 < 2*k), Nat.div_eq_of_lt (by omega : 1 < 2*k), Nat.add_zero]

lemma tail_start {j d v : ℕ} (hj : 1 ≤ j) (hd : Odd d) (hdc : d ≤ srsRowLen j) (hprod : j = d*v) :
    2*srsLegTail j d+d=2*v+1 := by
  have hrow := row_bound hj hdc
  rw [hprod, show 2*(d*v)=d*(2*v) by ring] at hrow
  have hv := Nat.le_of_mul_le_mul_left hrow hd.pos
  obtain ⟨u,hu⟩ := hd
  have hn : d + 1 + 2*(v-u-1) = 2*v := by omega
  have he : 2*j=d*(d+1+2*(v-u-1)) := by rw [hn,hprod]; ring
  rw [tail_exact (by omega) he]
  omega

lemma tail_end {j e w : ℕ} (hj : 1 ≤ j) (hepos : 1 ≤ e) (hec : e ≤ srsRowLen j) (hee : Even e)
    (hw : Odd w) (hprod : 2*j=e*w) : 2*srsLegTail j e+e=w+1 := by
  have hrow := row_bound hj hec
  rw [hprod] at hrow
  have hwge := Nat.le_of_mul_le_mul_left hrow hepos
  obtain ⟨t,ht⟩ := hee
  obtain ⟨u,hu⟩ := hw
  have hn : e+1+2*(u-t)=w := by omega
  have he : 2*j=e*(e+1+2*(u-t)) := by rw [hn]; exact hprod
  rw [tail_exact hepos he]
  omega

lemma centered_pair {j A d w : ℕ} (hj : 1 ≤ j) (hA : 1 ≤ A) (hd0 : Odd d) (hw0 : Odd w)
    (hprod : j=A*d*w) (hd : d ≤ srsRowLen j) (hdend : srsRowLen j < 2*A*d) :
    w ≤ srsRowLen j ∧ srsRowLen j < 2*A*w := by
  let c := srsRowLen j
  let e := 2*A*d
  have heq : e*w=2*j := by rw [hprod]; ring
  have eeven : e%2 = 0 := by dsimp [e]; rw [mul_assoc, Nat.mul_mod_right]
  have wodd := Nat.odd_iff.mp hw0
  constructor
  · by_contra! h
    have hce : c+1 ≤ e := by exact hdend
    have hcw : c+1 ≤ w := by exact h
    have hsep : e ≠ w := by omega
    have hlarge : (c+1)*(c+2) ≤ e*w := by
      rcases lt_or_gt_of_ne hsep with hlt | hgt
      · exact Nat.mul_le_mul hce (by omega)
      · rw [mul_comm e w]
        exact Nat.mul_le_mul hcw (by omega)
    have hrow : 2*j < (c+1)*(c+2) := (srsRowLen_spec hj).2.2
    omega
  · by_contra! h
    have hcpos : 1 ≤ c := (srsRowLen_spec hj).1
    have hmul : d*(2*A*w) ≤ c*c := Nat.mul_le_mul hd h
    have heq' : d*(2*A*w)=2*j := by rw [hprod]; ring
    have hrow : c*(c+1) ≤ 2*j := (srsRowLen_spec hj).2.1
    nlinarith only [hmul,heq',hrow,hcpos]

lemma internal_band_bound {j A d w : ℕ} (hj : 1 ≤ j) (hA : 1 ≤ A) (hd0 : Odd d) (hw0 : Odd w)
    (hprod : j=A*d*w) (hd : d ≤ srsRowLen j) (he : 2*A*d ≤ srsRowLen j) :
    j ≤ (srsLegTail j d - srsLegTail j (2*A*d))^2 := by
  let L := srsLegTail j d - srsLegTail j (2*A*d)
  have hstart := tail_start hj hd0 hd (v := A*w) (by rw [hprod]; ring)
  have hepos : 1 ≤ 2*A*d := Nat.mul_pos (Nat.mul_pos (by decide) hA) hd0.pos
  have hend := tail_end hj hepos he ⟨A*d,by ring⟩ hw0 (by rw [hprod]; ring)
  rw [← mul_assoc] at hstart
  have h1 : 2*srsLegTail j (2*A*d) ≤ 2*srsLegTail j d := by
    have hA1 : 1 ≤ 2*A := by omega
    have h1 := Nat.mul_le_mul_right d hA1
    have h2 := Nat.mul_le_mul_right w hA1
    simp only [one_mul] at h1 h2
    omega
  have hsum : 2*L=(2*A-1)*(d+w) := by
    have h3 : (2*A-1)*(d+w)+(d+w) = (2*A)*(d+w) := calc
      _ = (2*A-1)*(d+w)+1*(d+w) := by simp
      _ = _ := by rw [← Nat.add_mul, Nat.sub_add_cancel (by omega : 1 ≤ 2*A)]
    have h4 : (2*A)*(d+w)=2*A*d+(2*A)*w := by ring
    dsimp only [L]
    omega
  have hAM : 4*(d*w) ≤ (d+w)^2 := by nlinarith only [sq_nonneg ((d:ℤ)-(w:ℤ))]
  have hscale : 1 ≤ 2*A-1 := by omega
  have hA' : A ≤ 2*A-1 := by omega
  have hscale2 : A ≤ (2*A-1)^2 := by
    rw [pow_two]
    exact (show A*1 ≤ (2*A-1)*(2*A-1) by exact Nat.mul_le_mul hA' hscale).trans' (by simp)
  have hsq : 4*j ≤ (2*L)^2 := calc
    4*j = A*(4*(d*w)) := by rw [hprod]; ring
    _ ≤ (2*A-1)^2*(d+w)^2 := Nat.mul_le_mul hscale2 hAM
    _ = (2*L)^2 := by rw [hsum, mul_pow]
  change j ≤ L^2
  nlinarith only [hsq]

lemma central_band_bound {j d v : ℕ} (hj : 1 ≤ j) (hd0 : Odd d) (hdc : d ≤ srsRowLen j)
    (hprod : j=d*v) (hsmall : d ≤ v) : j ≤ (2*srsLegTail j d-1)^2 := by
  have hstart := tail_start hj hd0 hdc hprod
  let L := 2*srsLegTail j d-1
  have hpos := srsLegTail_pos hj hd0.pos hdc
  have hLv : v ≤ L := by dsimp [L]; omega
  have hLd : d ≤ L := hsmall.trans hLv
  calc
    j = d*v := hprod
    _ ≤ L*L := Nat.mul_le_mul hLd hLv
    _ = _ := by rw [pow_two]

end OMA.A386608

namespace OMA.A386608
open OMA.S_oeis_a386608 OMA.A240062Proof OMA.A357581Transfer

def PositiveSpan (L : List ℤ) (u v : ℕ) : Prop :=
  ∀ t, u ≤ t → t < v → ∃ w : ℤ, L[t]? = some w ∧ 0 < w

lemma active_positive {j m q d i : ℕ} (hq : Odd q) (heq : j=2^m*q) (hj : 1 ≤ j)
    (hd : d ∈ q.divisors) (hi : i ≤ srsRowLen j) (hlo : d ≤ i) (hhi : i < 2^(m+1)*d) :
    0 < srsLegWidth j i := by
  rw [width_as_count hq heq (hi.trans (row_le_twice hj))]
  have hdmem : d ∈ q.divisors.filter (fun e => e ≤ i ∧ i < 2^(m+1)*e) := Finset.mem_filter.mpr ⟨hd,hlo,hhi⟩
  exact_mod_cast (Finset.card_pos.mpr ⟨d,hdmem⟩)

lemma half_positive_band {j m q d e : ℕ} (hq : Odd q) (heq : j=2^m*q) (hj : 1 ≤ j)
    (hd : d ∈ q.divisors) (hde : d ≤ e) (he : e ≤ srsRowLen j+1) (hee : e ≤ 2^(m+1)*d) :
    PositiveSpan (srsWidthsHalf j) (boundary j d) (boundary j e) := by
  have hdp := Nat.pos_of_mem_divisors hd
  intro t ht hu
  obtain ⟨i,hdi,hie,_,hic,hw⟩ := band_locate hj hdp hde he ht hu
  exact ⟨_,hw,active_positive hq heq hj hd hic hdi (hie.trans_le hee)⟩

lemma left_to_full_span {j u v : ℕ} (hj : 1 ≤ j) (hv : v≤j)
    (h : PositiveSpan (srsWidthsHalf j) u v) : PositiveSpan (srsWidthsFull j) u v := by
  intro t hlo hhi
  rw [full_left hj (hhi.trans_le hv)]
  exact h t hlo hhi

lemma mirror_span {j u v : ℕ} (hj : 1 ≤ j) (hv : v≤2*j-1)
    (h : PositiveSpan (srsWidthsFull j) u v) :
    PositiveSpan (srsWidthsFull j) (2*j-1-v) (2*j-1-u) := by
  intro t hlo hhi
  have ht : t < 2*j-1 := by omega
  obtain ⟨w,hw,hpos⟩ := h (2*j-2-t) (by omega) (by omega)
  exact ⟨w, (full_mirror hj ht).symm.trans hw, hpos⟩

lemma center_span {j u : ℕ} (hj : 1 ≤ j) (hu : u<j)
    (h : PositiveSpan (srsWidthsHalf j) u j) : PositiveSpan (srsWidthsFull j) u (2*j-1-u) := by
  have hl := left_to_full_span hj le_rfl h
  have hr := mirror_span hj (v:=j) (by omega) hl
  intro t ht ht'
  by_cases hleft : t<j
  · exact hl t ht hleft
  · exact hr t (by omega) ht'

lemma large_positive_span {j t : ℕ} {z : ℤ} (hj : 1 ≤ j) (ht : t < 2*j-1)
    (hz : (srsWidthsFull j)[t]? = some z) (hpos : 0 < z) :
    ∃ u v : ℕ, u≤t ∧ t<v ∧ v≤2*j-1 ∧ j≤(v-u)^2 ∧ PositiveSpan (srsWidthsFull j) u v := by
  let c := srsRowLen j
  let s := if t<j then t else 2*j-2-t
  have hs : s<j := by dsimp [s]; split <;> omega
  have hzhalf : (srsWidthsHalf j)[s]? = some z := by
    dsimp [s]
    split
    · rw [← full_left hj ‹t<j›]; exact hz
    · rw [← full_right hj (by omega) ht]; exact hz
  obtain ⟨i,hi,hic,hlo,hhi,hw⟩ := half_locate hj hs
  have hzw : srsLegWidth j i = z := by rw [hzhalf] at hw; simpa using hw.symm
  obtain ⟨m,q,hq,heq⟩ := exists_two_pow_mul_odd j hj
  let A := 2^m
  have hA : 1≤A := Nat.pow_pos (by decide)
  let B := 2*A
  have hB : 2^(m+1)=B := by dsimp [B,A]; rw [pow_succ']
  have hc' := width_as_count hq heq (hic.trans (row_le_twice hj))
  rw [hzw,hB] at hc'
  have hcc : 0 < (q.divisors.filter fun d => d ≤ i ∧ i < B*d).card := by
    exact_mod_cast hc' ▸ hpos
  obtain ⟨d,hd⟩ := Finset.card_pos.mp hcc
  obtain ⟨hd, hdi, hie⟩ := Finset.mem_filter.mp hd
  obtain ⟨w,hwprod⟩ := (Nat.mem_divisors.mp hd).1
  have hdodd : Odd d := Odd.of_dvd_nat hq (Nat.mem_divisors.mp hd).1
  have hdpos : 1 ≤ d := hdodd.pos
  have hwdiv : w ∣ q := ⟨d,by rw [hwprod,mul_comm]⟩
  have hwodd : Odd w := Odd.of_dvd_nat hq hwdiv
  have hwmem : w ∈ q.divisors := Nat.mem_divisors.mpr ⟨hwdiv,hq.pos.ne'⟩
  have hprod : j=A*d*w := by rw [heq,hwprod]; dsimp [A]; ring
  have hdc : d ≤ c := hdi.trans hic
  have hds : boundary j d ≤ s := (boundary_mono hj hdpos hdi (by omega)).trans hlo
  by_cases he : B*d ≤ c
  · let u := boundary j d
    let v := boundary j (B*d)
    have hse : s < v := hhi.trans_le (boundary_mono hj (by omega) (by omega : i+1 ≤ B*d) (by omega))
    have hvj : v≤j := Nat.sub_le _ _
    have hx : j≤(v-u)^2 := by
      have hb := internal_band_bound hj hA hdodd hwodd hprod hdc he
      have hdt := tail_le hj (k:=d) (by omega)
      have het := tail_le hj (k:=B*d) (by omega)
      have ve : v-u=srsLegTail j d - srsLegTail j (B*d) := by dsimp [v,u,boundary]; omega
      rw [ve]
      exact hb
    have hband := left_to_full_span hj hvj (half_positive_band hq heq hj hd (e:=B*d) (by dsimp [B]; nlinarith) (by omega) (by rw [hB]))
    by_cases hleft : t<j
    · simp only [s, if_pos hleft] at hds hse
      exact ⟨u,v,hds,hse,by omega,hx,hband⟩
    · simp only [s, if_neg hleft] at hds hse
      have e : (2*j-1-u) - (2*j-1-v)=v-u := by omega
      exact ⟨2*j-1-v,2*j-1-u,by omega,by omega,by omega,by rw [e]; exact hx,
        mirror_span hj (by omega) hband⟩
  · have hce : c < B*d := by omega
    obtain ⟨hwc,hwce⟩ := centered_pair hj hA hdodd hwodd hprod hdc hce
    let d' := min d w
    let w' := max d w
    have hchoose : (d'=d ∧ w'=w) ∨ (d'=w ∧ w'=d) := by
      dsimp [d',w']; rcases le_total d w with le | le
      · exact Or.inl ⟨min_eq_left le,max_eq_right le⟩
      · exact Or.inr ⟨min_eq_right le,max_eq_left le⟩
    have hp : d' ∈ q.divisors ∧ Odd d' ∧ d' ≤ c ∧ c < B*d' ∧ j=d'*(A*w') := by
      rcases hchoose with ⟨e1,e2⟩ | ⟨e1,e2⟩
      · rw [e1,e2]; exact ⟨hd,hdodd,hdc,hce,by rw [hprod]; ring⟩
      · rw [e1,e2]; exact ⟨hwmem,hwodd,hwc,hwce,by rw [hprod]; ring⟩
    obtain ⟨hd'mem,hd'odd,hd'c,hcend,hj'⟩ := hp
    let u := boundary j d'
    let v := 2*j-1-u
    have hud : u≤boundary j d := boundary_mono hj hd'odd.pos (min_le_left _ _) (by omega)
    have hus := hud.trans hds
    have huj : u<j := hus.trans_lt hs
    have hu : u≤t := by dsimp [s] at hus; split at hus <;> omega
    have hvt : t<v := by dsimp [v,s] at *; split at hus <;> omega
    have hpart := half_positive_band hq heq hj hd'mem (e:=c+1) (by omega) (by omega) (by rw [hB]; omega)
    have ec : boundary j (c+1)=j := by simp [boundary,c,srsLegTail_succ_rowLen hj]
    rw [ec] at hpart
    have hle : d'≤A*w' := by
      have hmin : d'≤w' := min_le_max
      exact hmin.trans (by simpa using Nat.mul_le_mul_right w' hA)
    have hbound := central_band_bound hj hd'odd hd'c hj' hle
    have hta := tail_le hj (k:=d') (by omega)
    have ev : v-u=2*srsLegTail j d'-1 := by dsimp [v,u,boundary]; omega
    exact ⟨u,v,hu,hvt,by omega,by rw [ev]; exact hbound,center_span hj huj hpart⟩

end OMA.A386608

namespace OMA.A386608
open OMA.S_oeis_a386608 OMA.A240062Proof OMA.A357581Transfer

lemma prime_square_row {p a : ℕ} (hp : p.Prime) (hodd : Odd p) (ha : 1 ≤ a) :
    let d := p^a
    let j := d^2
    d ≤ srsRowLen j ∧ srsRowLen j < 2*d ∧ 1 < d := by
  let d := p^a
  let j := d^2
  let c := srsRowLen j
  change d ≤ c ∧ c<2*d ∧ 1<d
  have hd2 : 2 ≤ d := hp.two_le.trans (by
    have h := Nat.pow_le_pow_right hp.pos ha
    simpa [d] using h)
  have hj : 1 ≤ j := pow_pos (pow_pos hp.pos a) 2
  obtain ⟨_,hcl,hcu⟩ := srsRowLen_spec hj
  change c*(c+1) ≤ 2*j at hcl
  change 2*j < (c+1)*(c+2) at hcu
  have he : j=d*d := by dsimp [j]; ring
  rw [he] at hcl hcu
  refine ⟨?_,?_,by omega⟩
  · by_contra! tooSmall
    have hab : (c+1)*(c+2) ≤ d*(d+1) := Nat.mul_le_mul (by omega) (by omega)
    nlinarith only [hab,hcu,hd2]
  · by_contra! tooLarge
    have hab : (2*d)*(2*d+1) ≤ c*(c+1) := Nat.mul_le_mul tooLarge (by omega)
    nlinarith only [hab,hcl,hd2]

lemma prime_square_leg {p a : ℕ} (hp : p.Prime) (hodd : Odd p) (ha : 1 ≤ a) :
    let d := p^a
    let j := d^2
    (∀ i, d ≤ i → i ≤ srsRowLen j → srsLegWidth j i = 1) ∧ srsLegWidth j (d-1)=0 := by
  let d := p^a
  let j := d^2
  let c := srsRowLen j
  change (∀ i, d ≤ i → i ≤ c → srsLegWidth j i=1) ∧ srsLegWidth j (d-1)=0
  have row : d ≤ c ∧ c < 2*d ∧ 1 < d := prime_square_row hp hodd ha
  obtain ⟨hl,hu,hd⟩ := row
  have hp3 : 3 ≤ p := by have := hp.two_le; have := Nat.odd_iff.mp hodd; omega
  have dj : j=p^(2*a) := by dsimp [j,d]; rw [← pow_mul]; congr 1; omega
  have hoddD : Odd d := hodd.pow
  have jodd : Odd j := hoddD.pow
  have jpos : 1 ≤ j := pow_pos (pow_pos hp.pos a) 2
  have hfactor : j=2^0*j := by simp
  have wc (i : ℕ) (hi : i ≤ c) : srsLegWidth j i = ((j.divisors.filter fun e => e ≤ i ∧ i<2*e).card : ℤ) := by
    simpa using width_as_count jodd hfactor (hi.trans (row_le_twice jpos))
  have hm {e : ℕ} (he : e ∈ j.divisors) : ∃ l, e=p^l := by
    rw [dj, Nat.mem_divisors_prime_pow hp] at he
    obtain ⟨l,_,h⟩ := he
    exact ⟨l,h⟩
  have small {l : ℕ} (h : l<a) : 2*p^l < d:= by
    have hp' : 0<p^l := pow_pos hp.pos _
    have hmon := Nat.pow_le_pow_right hp.pos (show l+1 ≤ a by omega)
    rw [pow_succ] at hmon
    have hmon2 : 3*p^l ≤ p^l*p := by simpa [mul_comm] using Nat.mul_le_mul_left (p^l) hp3
    exact (show 2*p^l < 3*p^l by omega).trans_le (hmon2.trans hmon)
  have large {l : ℕ} (h : a<l) : c < p^l := by
    have hmon := Nat.pow_le_pow_right hp.pos (show a+1 ≤ l by omega)
    rw [pow_succ] at hmon
    have hmon2 : 2*d ≤ p^a*p := by
      calc
        2*d = p^a*2 := by dsimp [d]; ring
        _ ≤ _ := Nat.mul_le_mul_left (p^a) hp.two_le
    exact hu.trans_le (hmon2.trans hmon)
  have hdm : d ∈ j.divisors := by
    rw [dj,Nat.mem_divisors_prime_pow hp]
    exact ⟨a,by omega,rfl⟩
  constructor
  · intro i hli hui
    rw [wc i hui]
    have he : (j.divisors.filter fun e => e ≤ i ∧ i<2*e) = {d} := by
      ext e
      simp only [Finset.mem_filter,Finset.mem_singleton]
      constructor
      · rintro ⟨hem,hel,heu⟩
        obtain ⟨l,rfl⟩ := hm hem
        have hla : l=a := by
          rcases lt_trichotomy l a with hh | hh | hh
          · have hsmall := small hh
            omega
          · exact hh
          · have hh' := large hh
            omega
        rw [hla]
      · rintro rfl
        exact ⟨hdm,hli,hui.trans_lt hu⟩
    rw [he,Finset.card_singleton]
    norm_num
  · have hc' : d-1 ≤ c := by omega
    rw [wc _ hc']
    have he : (j.divisors.filter fun e => e ≤ d-1 ∧ d-1<2*e) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro e h
      obtain ⟨hem,hel,heu⟩ := Finset.mem_filter.mp h
      obtain ⟨l,rfl⟩ := hm hem
      rcases lt_trichotomy l a with hh | hh | hh
      · have hsmall := small hh
        omega
      · rw [hh] at hel
        change d ≤ d-1 at hel
        omega
      · have hh' := large hh
        omega
    rw [he,Finset.card_empty]
    norm_num

lemma prime_square_span {p a : ℕ} (hp : p.Prime) (hodd : Odd p) (ha : 1 ≤ a) :
    let d := p^a
    let j := d^2
    ∃ u v : ℕ, u<v ∧ v ≤ (srsWidthsFull j).length ∧ v-u=d ∧
      (∀ t, u ≤ t → t<v → (srsWidthsFull j).getD t 0=1) ∧
      (0<u → (srsWidthsFull j).getD (u-1) 0 ≤ 0) ∧ (srsWidthsFull j).getD v 0 ≤ 0 := by
  let d := p^a
  let j := d^2
  let c := srsRowLen j
  let u := boundary j d
  let v := 2*j-1-u
  change ∃ u v : ℕ, u<v ∧ v ≤ (srsWidthsFull j).length ∧ v-u=d ∧
    (∀ t, u ≤ t → t<v → (srsWidthsFull j).getD t 0=1) ∧
    (0<u → (srsWidthsFull j).getD (u-1) 0 ≤ 0) ∧ (srsWidthsFull j).getD v 0 ≤ 0
  have row : d ≤ c ∧ c < 2*d ∧ 1 < d := prime_square_row hp hodd ha
  obtain ⟨hd,hdc,hd2⟩ := row
  have leg : (∀ i, d ≤ i → i ≤ c → srsLegWidth j i = 1) ∧ srsLegWidth j (d-1)=0 :=
    prime_square_leg hp hodd ha
  obtain ⟨hw,hzero⟩ := leg
  have hj : 1 ≤ j := pow_pos (pow_pos hp.pos a) 2
  have hdodd : Odd d := hodd.pow
  have ht := tail_start hj hdodd hd (v:=d) (by simp [j,pow_two])
  have htail := tail_le hj (k:=d) (by omega)
  have hpos := srsLegTail_pos hj hdodd.pos hd
  have hprev := srsLegTail_sub_pos hj (k:=d-1) (by omega) (by omega)
  rw [show d-1+1=d by omega] at hprev
  have hcD : d ≤ srsRowLen j := hd
  have hcd : c = srsRowLen j := rfl
  have hprevle := tail_le hj (k:=d-1) (by omega)
  have hbprev : boundary j (d-1)<u := by dsimp [boundary,u]; omega
  have hu : 0<u := by omega
  have huj : u<j := by dsimp [boundary,u]; omega
  have hc1 : boundary j (c+1)=j := by simp [boundary,c,srsLegTail_succ_rowLen hj]
  have hd2t : v-u=d := by dsimp [v,u,boundary]; omega
  have hz : (srsWidthsFull j)[u-1]? = some 0 := by
    rw [full_left hj (by omega)]
    obtain ⟨i,hil,hiu,_,_,hv⟩ := band_locate hj (d:=d-1) (e:=d) (t:=u-1) (by omega) (by omega)
      (by omega) (by omega) (by change u-1<u; omega)
    have h' : i=d-1 := by omega
    rw [h',hzero] at hv
    exact hv
  have left_eq {t} (hlo : u ≤ t) (hhi : t<j) : (srsWidthsFull j)[t]? = some 1 := by
    rw [full_left hj hhi]
    obtain ⟨i,hil,_,_,hic,hw'⟩ := band_locate hj (d:=d) (e:=c+1) (t:=t) (by omega) (by omega) (by omega)
      hlo (by rwa [hc1])
    rw [hw i hil hic] at hw'
    exact hw'
  have hfull := full_length hj
  refine ⟨u,v,by omega,by omega,hd2t,?_,?_,?_⟩
  · intro t hlo hhi
    rw [List.getD_eq_getElem?_getD]
    by_cases hl : t<j
    · simp [left_eq hlo hl]
    · have htf : t<2*j-1 := by omega
      have hm : (srsWidthsFull j)[2*j-2-t]? = some 1 := left_eq (by omega) (by omega)
      rw [full_mirror hj htf] at hm
      simp [hm]
  · intro _
    simp [List.getD_eq_getElem?_getD,hz]
  · rw [List.getD_eq_getElem?_getD]
    have hv : v<2*j-1 := by omega
    have hm := full_mirror hj hv
    have he : 2*j-2-v = u-1 := by omega
    rw [he,hz] at hm
    simp [← hm]

end OMA.A386608

namespace OMA.A386608Runs

open OMA.S_oeis_a386608

private theorem sum_nonneg_of_all_pos (l : List ℤ) (h : ∀ x ∈ l, 0 < x) : 0 ≤ l.sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.sum_cons]
    exact add_nonneg (le_of_lt (h x (by simp))) (ih (fun y hy => h y (by simp [hy])))

private theorem sum_pos_of_all_pos (l : List ℤ) (hne : l ≠ []) (h : ∀ x ∈ l, 0 < x) : 0 < l.sum := by
  cases l with
  | nil => contradiction
  | cons x xs =>
    rw [List.sum_cons]
    exact add_pos_of_pos_of_nonneg (h x (by simp))
      (sum_nonneg_of_all_pos xs (fun y hy => h y (by simp [hy])))

private theorem getLastD_cons_of_ne_nil (x : ℤ) (l : List ℤ) (hne : l ≠ []) :
    (x :: l).getLastD 0 = l.getLastD 0 := by
  rw [List.getLastD_cons]
  simp only [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hne, Option.getD_some]

/-- The run currently being accumulated, ending at the first nonpositive entry or at the list end. -/
private def firstRun (acc s : ℤ) (l : List ℤ) : Prop :=
  ∃ block post, l = block ++ post ∧ (∀ x ∈ block, 0 < x) ∧
    post.headD 0 ≤ 0 ∧ 0 < acc + block.sum ∧ acc + block.sum = s

/-- A complete positive run following a nonempty prefix in the list. -/
private def laterRun (s : ℤ) (l : List ℤ) : Prop :=
  ∃ pre block post, l = pre ++ block ++ post ∧ pre ≠ [] ∧ block ≠ [] ∧
    (∀ x ∈ block, 0 < x) ∧ pre.getLastD 0 ≤ 0 ∧ post.headD 0 ≤ 0 ∧ block.sum = s

private theorem firstRun_pos (acc s x : ℤ) (xs : List ℤ) (hx : 0 < x) :
    firstRun acc s (x :: xs) ↔ firstRun (acc + x) s xs := by
  constructor
  · rintro ⟨block, post, heq, hpos, hpost, hsum, hs⟩
    cases block with
    | nil =>
      have hpost' : post = x :: xs := by simpa using heq.symm
      rw [hpost', List.headD_cons] at hpost
      omega
    | cons y block =>
      obtain ⟨rfl, htail⟩ := List.cons.inj heq
      refine ⟨block, post, htail, fun z hz => hpos z (by simp [hz]), hpost, ?_, ?_⟩
      · simpa [List.sum_cons, add_assoc] using hsum
      · simpa [List.sum_cons, add_assoc] using hs
  · rintro ⟨block, post, heq, hpos, hpost, hsum, hs⟩
    refine ⟨x :: block, post, congrArg (List.cons x) heq, ?_, hpost, ?_, ?_⟩
    · intro z hz
      simp only [List.mem_cons] at hz
      exact hz.elim (fun h => h ▸ hx) (hpos z)
    · simpa [List.sum_cons, add_assoc] using hsum
    · simpa [List.sum_cons, add_assoc] using hs

private theorem laterRun_pos (s x : ℤ) (xs : List ℤ) (hx : 0 < x) :
    laterRun s (x :: xs) ↔ laterRun s xs := by
  constructor
  · rintro ⟨pre, block, post, heq, hpre, hblock, hpos, hlast, hpost, hs⟩
    cases pre with
    | nil => contradiction
    | cons y pre =>
      obtain ⟨rfl, htail⟩ := List.cons.inj heq
      have hpre' : pre ≠ [] := by
        rintro rfl
        simp at hlast
        omega
      rw [getLastD_cons_of_ne_nil _ _ hpre'] at hlast
      exact ⟨pre, block, post, htail, hpre', hblock, hpos, hlast, hpost, hs⟩
  · rintro ⟨pre, block, post, heq, hpre, hblock, hpos, hlast, hpost, hs⟩
    exact ⟨x :: pre, block, post, congrArg (List.cons x) heq, by simp, hblock,
      hpos, (getLastD_cons_of_ne_nil _ _ hpre).symm ▸ hlast, hpost, hs⟩

private theorem firstRun_nonpos (acc s x : ℤ) (xs : List ℤ) (hx : x ≤ 0) :
    firstRun acc s (x :: xs) ↔ 0 < acc ∧ acc = s := by
  constructor
  · rintro ⟨block, post, heq, hpos, _, hsum, hs⟩
    cases block with
    | nil => simpa using And.intro hsum hs
    | cons y block =>
      have hxy := (List.cons.inj heq).1
      subst y
      exact (not_lt_of_ge hx (hpos x (by simp))).elim
  · rintro ⟨hacc, rfl⟩
    exact ⟨[], x :: xs, rfl, by simp, hx, by simpa, by simp⟩

private theorem laterRun_nonpos (s x : ℤ) (xs : List ℤ) (hx : x ≤ 0) :
    laterRun s (x :: xs) ↔ firstRun 0 s xs ∨ laterRun s xs := by
  constructor
  · rintro ⟨pre, block, post, heq, hpre, hblock, hpos, hlast, hpost, hs⟩
    cases pre with
    | nil => contradiction
    | cons y pre =>
      obtain ⟨rfl, htail⟩ := List.cons.inj heq
      by_cases hpre' : pre = []
      · subst pre
        refine Or.inl ⟨block, post, htail, hpos, hpost, ?_, ?_⟩
        · simpa using sum_pos_of_all_pos block hblock hpos
        · simpa using hs
      · rw [getLastD_cons_of_ne_nil _ _ hpre'] at hlast
        exact Or.inr ⟨pre, block, post, htail, hpre', hblock, hpos, hlast, hpost, hs⟩
  · rintro (⟨block, post, heq, hpos, hpost, hsum, hs⟩ |
           ⟨pre, block, post, heq, hpre, hblock, hpos, hlast, hpost, hs⟩)
    · have hblock : block ≠ [] := by
        rintro rfl
        simp at hsum
      exact ⟨[x], block, post, congrArg (List.cons x) heq, by simp, hblock,
        hpos, hx, hpost, by simpa using hs⟩
    · exact ⟨x :: pre, block, post, congrArg (List.cons x) heq, by simp, hblock,
        hpos, (getLastD_cons_of_ne_nil _ _ hpre).symm ▸ hlast, hpost, hs⟩

private theorem mem_posRunSumsAux_acc (acc s : ℤ) (l : List ℤ) :
    s ∈ posRunSumsAux acc l ↔ firstRun acc s l ∨ laterRun s l := by
  induction l generalizing acc with
  | nil =>
    have hfirst : firstRun acc s [] ↔ 0 < acc ∧ acc = s := by
      constructor
      · rintro ⟨block, post, heq, _, _, hsum, hs⟩
        have hblock : block = [] := (List.append_eq_nil_iff.mp heq.symm).1
        subst block
        simpa using And.intro hsum hs
      · rintro ⟨hacc, rfl⟩
        exact ⟨[], [], rfl, by simp, by simp, by simpa, by simp⟩
    have hlater : ¬ laterRun s [] := by
      rintro ⟨pre, block, post, heq, hpre, _, _, _, _, _⟩
      exact hpre ((List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp heq.symm).1).1)
    by_cases hacc : 0 < acc <;> simp [posRunSumsAux, hacc, hfirst, hlater, eq_comm]
  | cons x xs ih =>
    by_cases hx : 0 < x
    · rw [posRunSumsAux, if_pos hx, ih, firstRun_pos _ _ _ _ hx, laterRun_pos _ _ _ hx]
    · rw [posRunSumsAux, if_neg hx, List.mem_append, ih, firstRun_nonpos _ _ _ _ (le_of_not_gt hx),
        laterRun_nonpos _ _ _ (le_of_not_gt hx)]
      by_cases hacc : 0 < acc <;> simp [hacc, eq_comm]

theorem mem_posRunSumsAux_iff (s : ℤ) (l : List ℤ) :
    s ∈ posRunSumsAux 0 l ↔
      ∃ pre block post, l = pre ++ block ++ post ∧ block ≠ [] ∧
        (∀ x ∈ block, 0 < x) ∧ pre.getLastD 0 ≤ 0 ∧ post.headD 0 ≤ 0 ∧ block.sum = s := by
  rw [mem_posRunSumsAux_acc]
  constructor
  · rintro (⟨block, post, heq, hpos, hpost, hsum, hs⟩ |
          ⟨pre, block, post, heq, _, hblock, hpos, hpre, hpost, hs⟩)
    · have hblock : block ≠ [] := by
        rintro rfl
        simp at hsum
      exact ⟨[], block, post, heq, hblock, hpos, by simp, hpost, by simpa using hs⟩
    · exact ⟨pre, block, post, heq, hblock, hpos, hpre, hpost, hs⟩
  · rintro ⟨pre, block, post, heq, hblock, hpos, hpre, hpost, hs⟩
    by_cases hpre' : pre = []
    · subst pre
      refine Or.inl ⟨block, post, heq, hpos, hpost, ?_, ?_⟩
      · simpa using sum_pos_of_all_pos block hblock hpos
      · simpa using hs
    · exact Or.inr ⟨pre, block, post, heq, hpre', hblock, hpos, hpre, hpost, hs⟩

theorem positive_interval_contained (pre block post : List ℤ) (a b : ℕ)
    (hpre : pre.getLastD 0 ≤ 0) (hpost : post.headD 0 ≤ 0)
    (hleft : a < pre.length + block.length) (hright : pre.length < b)
    (hpos : ∀ i, a ≤ i → i < b → 0 < (pre ++ block ++ post).getD i 0) :
    pre.length ≤ a ∧ b ≤ pre.length + block.length := by
  constructor
  · by_contra! h
    have hi : pre.length - 1 < pre.length := by omega
    have hp := hpos (pre.length - 1) (by omega) (by omega)
    rw [List.getD_append _ _ _ _ (by simp; omega), List.getD_append _ _ _ _ hi,
      List.getD_eq_getElem?_getD, ← List.getLast?_eq_getElem?, ← List.getLastD_eq_getLast?] at hp
    exact (not_lt_of_ge hpre) hp
  · by_contra! h
    have hp := hpos (pre.length + block.length) (by omega) h
    rw [List.getD_append_right _ _ _ _ (by simp), List.length_append, Nat.sub_self,
      ← List.headD_eq_getD] at hp
    exact (not_lt_of_ge hpost) hp

theorem length_le_sum_of_all_pos (l : List ℤ) (h : ∀ x ∈ l, 0 < x) :
    (l.length : ℤ) ≤ l.sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have hxs := ih (fun y hy => h y (by simp [hy]))
    simp only [List.length_cons, List.sum_cons, Nat.cast_add, Nat.cast_one]
    omega

theorem mem_posRunSumsAux_of_unit_span (l : List ℤ) (u v : ℕ)
    (huv : u < v) (hv : v ≤ l.length)
    (hunit : ∀ i, u ≤ i → i < v → l.getD i 0 = 1)
    (hleft : 0 < u → l.getD (u - 1) 0 ≤ 0)
    (hright : l.getD v 0 ≤ 0) :
    ((v - u : ℕ) : ℤ) ∈ posRunSumsAux 0 l := by
  let pre := l.take u
  let block := (l.drop u).take (v - u)
  let post := l.drop v
  have hpreLen : pre.length = u := List.length_take_of_le (by omega)
  have hlen : block.length = v - u := by
    apply List.length_take_of_le
    rw [List.length_drop]
    omega
  have hsplit : l = pre ++ block ++ post := by
    have hdrop : (l.drop u).drop (v - u) = l.drop v := by
      rw [List.drop_drop, Nat.add_sub_of_le huv.le]
    change l = l.take u ++ (l.drop u).take (v - u) ++ l.drop v
    rw [List.append_assoc, ← hdrop, List.take_append_drop, List.take_append_drop]
  have hentries : ∀ z ∈ block, z = 1 := by
    intro z hz
    obtain ⟨i, hi, hzi⟩ := List.getElem_of_mem hz
    have heq : block[i]? = some z := by
      rw [List.getElem?_eq_getElem hi, hzi]
    change ((l.drop u).take (v - u))[i]? = some z at heq
    rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop] at heq
    have hval := hunit (u + i) (by omega) (by omega)
    rwa [List.getD_eq_getElem?_getD, heq] at hval
  apply (mem_posRunSumsAux_iff _ _).2
  refine ⟨pre, block, post, hsplit, ?_, ?_, ?_, ?_, ?_⟩
  · intro hempty
    have hzero : block.length = 0 := by rw [hempty]; rfl
    omega
  · intro z hz
    rw [hentries z hz]
    decide
  · by_cases hu : u = 0
    · simp [pre, hu]
    · rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, hpreLen]
      change ((l.take u)[u - 1]?).getD 0 ≤ 0
      rw [List.getElem?_take_of_lt (by omega), ← List.getD_eq_getElem?_getD]
      exact hleft (by omega)
  · rw [List.headD_eq_getD, List.getD_eq_getElem?_getD]
    change ((l.drop v)[0]?).getD 0 ≤ 0
    rw [List.getElem?_drop, Nat.add_zero, ← List.getD_eq_getElem?_getD]
    exact hright
  · have hrep : block = List.replicate (v - u) (1 : ℤ) :=
      List.eq_replicate_iff.mpr ⟨hlen, hentries⟩
    rw [hrep, List.sum_replicate_int, mul_one]

end OMA.A386608Runs


namespace OMA.A386608
open OMA.S_oeis_a386608 OMA.A386608Runs

lemma part_bound {j : ℕ} (hj : 1 ≤ j) {s : ℤ} (hs : s ∈ srsPartsList j) :
    ∃ n : ℕ, j ≤ n^2 ∧ (n:ℤ) ≤ s := by
  unfold srsPartsList at hs
  obtain ⟨pre,block,post,hdecomp,hne,hpositive,hpre,hpost,hsum⟩ :=
    (mem_posRunSumsAux_iff s (srsWidthsFull j)).mp hs
  obtain ⟨z,rest,rfl⟩ : ∃ z rest, block=z::rest := by
    cases block with
    | nil => contradiction
    | cons z rest => exact ⟨z,rest,rfl⟩
  let t := pre.length
  have hlen := full_length hj
  rw [hdecomp] at hlen
  simp only [List.length_append,List.length_cons] at hlen
  have ht : t<2*j-1 := by dsimp [t]; omega
  have hz : (srsWidthsFull j)[t]?=some z := by
    rw [hdecomp,List.getElem?_append_left (by simp [t]),List.getElem?_append_right (by simp [t])]
    simp [t]
  obtain ⟨u,v,hlu,hvt,hv,hsq,hspan⟩ := large_positive_span hj ht hz (hpositive z (by simp))
  have subset := positive_interval_contained pre (z::rest) post u v hpre hpost
    (by simp [t] at hlu ⊢; omega) (by simpa only [t] using hvt) (by
      intro r hrl hru
      obtain ⟨w,hw,hwp⟩ := hspan r hrl hru
      rw [← hdecomp, List.getD_eq_getElem?_getD, hw]
      exact hwp)
  have hlength : v-u ≤ (z::rest).length := by omega
  have hsum' := length_le_sum_of_all_pos (z::rest) hpositive
  refine ⟨v-u,hsq,?_⟩
  rw [← hsum]
  exact (show (↑(v-u):ℤ) ≤ ↑(z::rest).length by exact_mod_cast hlength).trans hsum'

lemma main_proof : type_of% @OMA.S_oeis_a386608.main := by
  constructor
  · intro n k hn hk hmin
    obtain ⟨L, hL, hle⟩ := part_bound hk hmin.1
    have hLn : L ≤ n := by exact_mod_cast hle
    exact hL.trans (Nat.pow_le_pow_left hLn 2)
  · intro p a hp ho ha
    let d := p^a
    let j := d^2
    change isMinSRSPart j d
    have hj : 1 ≤ j := pow_pos (pow_pos hp.pos a) 2
    obtain ⟨u,v,huv,hv,hvu,hentries,hleft,hright⟩ := prime_square_span hp ho ha
    change v-u=d at hvu
    constructor
    · unfold srsPartsList
      rw [← hvu]
      exact mem_posRunSumsAux_of_unit_span (srsWidthsFull j) u v huv hv hentries hleft hright
    · intro s hs
      obtain ⟨L,hL,hle⟩ := part_bound hj hs
      have hdL : d ≤ L := by
        by_contra! h
        exact (not_lt_of_ge hL) (Nat.pow_lt_pow_left h (by decide : (2:ℕ)≠0))
      exact (show (d:ℤ) ≤ (L:ℤ) by exact_mod_cast hdL).trans hle

end OMA.A386608

theorem OMA.solution : type_of% @OMA.S_oeis_a386608.main := OMA.A386608.main_proof

