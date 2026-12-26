module

public import Mathlib

@[expose] public section

open Finset Filter Asymptotics
open scoped BigOperators

set_option maxHeartbeats 4000000
set_option maxRecDepth 4096
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Erdos675Exact

def IsTranslation (A : Set ℕ) (n t : ℕ) : Prop :=
  1 ≤ t ∧ ∀ a : ℕ, 1 ≤ a → a ≤ n →
    (a ∈ A ↔ a + t ∈ A)

def HasTranslationProperty (A : Set ℕ) : Prop :=
  ∀ n : ℕ, ∃ t : ℕ, IsTranslation A n t

def composedOf (P : Set ℕ) : Set ℕ :=
  {m : ℕ | 0 < m ∧
    ∀ p : ℕ, p.Prime → p ∣ m → p ∈ P}

/-! SECTION 1: THE FACTORIAL TRANSLATION INVARIANT -/

theorem factorial_translation
    (P : Set ℕ) (B m n : ℕ)
    (hm : 0 < m) (hn : n ≤ B)
    (hlarge : ∀ a p : ℕ, 1 ≤ a → a ≤ n →
      p.Prime → B < p →
      p ∣ a + B.factorial * m → p ∈ P) :
    IsTranslation (composedOf P) n (B.factorial * m) := by
  refine ⟨Nat.succ_le_of_lt
    (Nat.mul_pos (Nat.factorial_pos B) hm), ?_⟩
  intro a ha han
  constructor
  · intro h
    refine ⟨by positivity, ?_⟩
    intro p hp hd
    by_cases hpb : p ≤ B
    · have hf : p ∣ B.factorial :=
        (hp.dvd_factorial).2 hpb
      have ht : p ∣ B.factorial * m :=
        dvd_mul_of_dvd_left hf m
      have hs := Nat.dvd_sub hd ht
      have he :
          a + B.factorial * m - B.factorial * m = a := by omega
      rw [he] at hs
      exact h.2 p hp hs
    · exact hlarge a p ha han hp (by omega) hd
  · intro h
    refine ⟨by omega, ?_⟩
    intro p hp hd
    have hpa : p ≤ a := Nat.le_of_dvd (by omega) hd
    have hf : p ∣ B.factorial :=
      (hp.dvd_factorial).2 (by omega)
    exact h.2 p hp
      (dvd_add hd (dvd_mul_of_dvd_left hf m))

/-! SECTION 2: UNIQUE LARGE-PRIME RESIDUES -/

theorem unique_large_residue
    (B a p i j : ℕ)
    (hp : p.Prime) (hBp : B < p)
    (hi : i < B) (hj : j < B)
    (h₁ : p ∣ a + B.factorial * (i + 1))
    (h₂ : p ∣ a + B.factorial * (j + 1)) :
    i = j := by
  have aux :
      ∀ u v : ℕ, u < v → v < B →
      p ∣ a + B.factorial * (u + 1) →
      p ∣ a + B.factorial * (v + 1) → False := by
    intro u v huv hv hu₁ hv₁
    have he :
        a + B.factorial * (v + 1) =
        (a + B.factorial * (u + 1)) +
          B.factorial * (v - u) := by
      have hh : v + 1 = (u + 1) + (v - u) := by omega
      conv_lhs => rw [hh]
      ring
    have hd := Nat.dvd_sub hv₁ hu₁
    rw [he, Nat.add_sub_cancel_left] at hd
    rcases (hp.dvd_mul).1 hd with hf | hg
    · have := (hp.dvd_factorial).1 hf
      omega
    · have hh := Nat.le_of_dvd (by omega : 0 < v - u) hg
      omega
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact aux i j h hj h₁ h₂
  · exact aux j i h hi h₂ h₁

/-! SECTION 3: FINITE PIGEONHOLE AVERAGING -/

def mediumPairs (n B c m : ℕ) : Finset (ℕ × ℕ) :=
  ((Icc 1 n) ×ˢ (Ioc B (B * c))).filter
    (fun z =>
      z.2.Prime ∧
      z.2 ∣ z.1 + B.factorial * (m + 1))

theorem medium_averaging
    (n B c : ℕ) (hB : 0 < B) :
    ∃ m < B, (mediumPairs n B c m).card ≤ n * c := by
  classical
  let T := (Icc 1 n) ×ˢ (Ioc B (B * c))
  have hsub : ∀ m, mediumPairs n B c m ⊆ T := by
    intro m
    exact Finset.filter_subset _ _
  have hdisj :
      (↑(range B) : Set ℕ).PairwiseDisjoint
        (mediumPairs n B c) := by
    intro i hi j hj hij
    change Disjoint (mediumPairs n B c i)
      (mediumPairs n B c j)
    rw [Finset.disjoint_left]
    intro z hzi hzj
    have hi' : i < B := Finset.mem_range.mp hi
    have hj' : j < B := Finset.mem_range.mp hj
    have ha := Finset.mem_filter.mp hzi
    have hb := Finset.mem_filter.mp hzj
    have hz := Finset.mem_product.mp ha.1
    have hp := Finset.mem_Ioc.mp hz.2
    exact hij
      (unique_large_residue B z.1 z.2 i j
        ha.2.1 hp.1 hi' hj' ha.2.2 hb.2.2)
  have hu :
      (range B).biUnion (mediumPairs n B c) ⊆ T := by
    intro z hz
    obtain ⟨m, hm, hzm⟩ := Finset.mem_biUnion.mp hz
    exact hsub m hzm
  have hsum :
      (∑ m ∈ range B, (mediumPairs n B c m).card)
        ≤ B * (n * c) := by
    rw [← Finset.card_biUnion hdisj]
    have hcard := Finset.card_le_card hu
    have ht : T.card ≤ B * (n * c) := by
      simp only [T, Finset.card_product]
      have h₁ : (Icc 1 n : Finset ℕ).card = n := by simp
      have h₂ : (Ioc B (B * c) : Finset ℕ).card ≤ B * c := by
        simp
      rw [h₁]
      calc
        n * (Ioc B (B * c) : Finset ℕ).card
            ≤ n * (B * c) := Nat.mul_le_mul_left n h₂
        _ = B * (n * c) := by ring
    exact hcard.trans ht
  by_contra! h
  have hlower :
      B * (n * c + 1) ≤
        ∑ m ∈ range B, (mediumPairs n B c m).card := by
    calc
      B * (n * c + 1) =
          ∑ _m ∈ range B, (n * c + 1) := by simp
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro m hm
        exact h m (Finset.mem_range.mp hm)
  rw [Nat.mul_add, Nat.mul_one] at hlower
  omega

/-! SECTION 4: LARGE PRIME FACTOR BUDGET -/

def largeFactors (B v : ℕ) : Finset ℕ :=
  v.primeFactors.filter (fun p => B < p)

theorem largeFactors_bound
    (B v : ℕ) (hB : 2 ≤ B) (hv : 0 < v)
    (hsize : v ≤ B ^ (B + 2)) :
    (largeFactors B v).card ≤ B + 2 := by
  classical
  let S := largeFactors B v
  have hprod : B ^ S.card ≤ v := by
    calc
      B ^ S.card = ∏ _p ∈ S, B := by simp
      _ ≤ ∏ p ∈ S, p := by
        apply Finset.prod_le_prod
        intro p hp
        exact Nat.le_of_lt (Finset.mem_filter.mp hp).2
      _ ≤ ∏ p ∈ v.primeFactors, p := by
        apply Finset.prod_le_prod_of_subset_of_one_le
        · exact Finset.filter_subset _ _
        · intro p hp _
          exact (Nat.prime_of_mem_primeFactors hp).one_le
      _ ≤ v :=
        Nat.le_of_dvd hv (Nat.prod_primeFactors_dvd v)
  have hpowers : B ^ S.card ≤ B ^ (B + 2) :=
    hprod.trans hsize
  by_contra! h
  have hh : B + 2 < S.card := h
  have hstrict : B ^ (B + 2) < B ^ S.card := by
    first
    | exact Nat.pow_lt_pow_right (by omega) hh
    | exact pow_lt_pow_right₀ (by omega) hh
    | exact?
  omega

theorem factorial_size
    (B a m : ℕ) (hB : 2 ≤ B)
    (ha : a ≤ B) (hm : m < B) :
    a + B.factorial * (m + 1) ≤ B ^ (B + 2) := by
  have hfac : B.factorial ≤ B ^ B :=
    Nat.factorial_le_pow B
  have hm' : m + 1 ≤ B := by omega
  have hBpos : 0 < B := by omega
  have hpow : 1 ≤ B ^ B :=
    Nat.succ_le_of_lt (pow_pos hBpos _)
  have hle : B ≤ B ^ B * B := by
    simpa using Nat.mul_le_mul_right B hpow
  calc
    a + B.factorial * (m + 1)
        ≤ B + B ^ B * B :=
      Nat.add_le_add ha (Nat.mul_le_mul hfac hm')
    _ ≤ 2 * (B ^ B * B) := by omega
    _ ≤ B * (B ^ B * B) :=
      Nat.mul_le_mul_right _ hB
    _ = B ^ (B + 2) := by
      rw [pow_succ, pow_succ]
      ring

/-! SECTION 5: A COMPLETE FINITE STAGE -/

theorem finite_stage
    (n B c : ℕ) (hB : 2 ≤ B) (hn : n ≤ B) :
    ∃ t : ℕ, ∃ S : Finset ℕ,
      0 < t ∧
      (∀ p ∈ S, p.Prime ∧ B < p) ∧
      (∀ P : Set ℕ, (↑S : Set ℕ) ⊆ P →
        IsTranslation (composedOf P) n t) ∧
      (S.filter (fun p => p ≤ B * c)).card ≤ n * c ∧
      S.card ≤ n * (B + 2) := by
  classical
  obtain ⟨m, hm, hmed⟩ :=
    medium_averaging n B c (by omega)
  let V := fun a : ℕ => a + B.factorial * (m + 1)
  let S := (Icc 1 n).biUnion
    (fun a => largeFactors B (V a))
  refine ⟨B.factorial * (m + 1), S,
    by positivity, ?_, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨a, ha, hpa⟩ := Finset.mem_biUnion.mp hp
    have hf := Finset.mem_filter.mp hpa
    exact ⟨Nat.prime_of_mem_primeFactors hf.1, hf.2⟩
  · intro P hP
    apply factorial_translation P B (m + 1) n
      (by omega) hn
    intro a p ha han hp hBp hd
    apply hP
    apply Finset.mem_biUnion.mpr
    refine ⟨a, Finset.mem_Icc.mpr ⟨ha, han⟩, ?_⟩
    apply Finset.mem_filter.mpr
    refine ⟨Nat.mem_primeFactors.mpr
      ⟨hp, hd, by dsimp [V]; positivity⟩, hBp⟩
  · have hs :
        S.filter (fun p => p ≤ B * c) ⊆
          (mediumPairs n B c m).image Prod.snd := by
      intro p hp
      have hh := Finset.mem_filter.mp hp
      obtain ⟨a, ha, hpa⟩ := Finset.mem_biUnion.mp hh.1
      have hf := Finset.mem_filter.mp hpa
      have hpf := Nat.mem_primeFactors.mp hf.1
      apply Finset.mem_image.mpr
      refine ⟨(a,p), ?_, rfl⟩
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_product.mpr
        ⟨ha, Finset.mem_Ioc.mpr ⟨hf.2, hh.2⟩⟩,
        hpf.1, hpf.2.1⟩
    exact (Finset.card_le_card hs).trans
      (Finset.card_image_le.trans hmed)
  · calc
      S.card ≤ ∑ a ∈ Icc 1 n,
          (largeFactors B (V a)).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ a ∈ Icc 1 n, (B + 2) := by
        apply Finset.sum_le_sum
        intro a ha
        apply largeFactors_bound B (V a) hB
        · dsimp [V]
          positivity
        · exact factorial_size B a m hB
            ((Finset.mem_Icc.mp ha).2.trans hn) hm
      _ = n * (B + 2) := by simp

/-! SECTION 6: QUANTITATIVE SPARSE STAGES -/

def weight (i : ℕ) : ℕ := 2 ^ (i + 1)

def scale (i : ℕ) : ℕ :=
  weight i * (3 * (i + 1) + 1)

theorem sparse_stage (i : ℕ) :
    ∃ t : ℕ, ∃ S : Finset ℕ,
      0 < t ∧
      (∀ p ∈ S, p.Prime ∧ i < p) ∧
      (∀ P : Set ℕ, (↑S : Set ℕ) ⊆ P →
        IsTranslation (composedOf P) (i + 1) t) ∧
      ∀ x : ℕ,
        ((S.filter (fun p => p ≤ x)).card : ℝ) ≤
          (x : ℝ) ^ (3 / 4 : ℝ) / (weight i : ℝ) := by
  classical
  let n := i + 1
  let w := weight i
  let b := scale i
  let B := b ^ 8
  let c := b ^ 4
  have hw : 0 < w := by
    dsimp [w, weight]
    positivity
  have hb : 2 ≤ b := by
    dsimp [b, scale, w] at *
    have hw1 : 1 ≤ weight i := by omega
    nlinarith [hw1]
  have hwb : 3 * w * n ≤ b := by
    dsimp [b, scale, w, n]
    nlinarith
  have hnb : n ≤ b := by
    nlinarith
  have hbB : b ≤ B := by
    change b ≤ b ^ 8
    calc
      b = b ^ 1 := by simp
      _ ≤ b ^ 8 := by
        first
        | exact Nat.pow_le_pow_right (by omega) (by decide)
        | exact pow_le_pow_right₀ (by omega) (by decide)
        | gcongr
  have hnB : n ≤ B := hnb.trans hbB
  have hB : 2 ≤ B := hb.trans hbB
  obtain ⟨t, S, ht, hp, htrans, hmed, htotal⟩ :=
    finite_stage n B c hB hnB
  refine ⟨t, S, ht, ?_, htrans, ?_⟩
  · intro p hpS
    have h := hp p hpS
    exact ⟨h.1, by dsimp [n] at hnB; omega⟩
  · intro x
    let k := (S.filter (fun p => p ≤ x)).card
    have hwR : 0 < (w : ℝ) := by exact_mod_cast hw
    change (k : ℝ) ≤
      (x : ℝ) ^ (3 / 4 : ℝ) / (w : ℝ)
    apply (le_div_iff₀ hwR).2
    by_cases hxB : x ≤ B
    · have he : S.filter (fun p => p ≤ x) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro p hpp
        have hf := Finset.mem_filter.mp hpp
        have := (hp p hf.1).2
        omega
      have hk : k = 0 := by simp [k, he]
      simp [hk]
      positivity
    · have hxB' : B ≤ x := by omega
      have hbR : 1 ≤ (b : ℝ) := by exact_mod_cast (by omega : 1 ≤ b)
      have hR1 :
          ((b : ℝ) ^ 8) ^ (3 / 4 : ℝ) = (b : ℝ) ^ 6 := by
        calc
          ((b : ℝ) ^ 8) ^ (3 / 4 : ℝ) =
              (b : ℝ) ^ ((8 : ℕ) * (3 / 4 : ℝ)) :=
            (Real.rpow_natCast_mul (by positivity) 8 _).symm
          _ = (b : ℝ) ^ (6 : ℝ) := by norm_num
          _ = (b : ℝ) ^ 6 := Real.rpow_natCast _ _
      have hR2 :
          ((b : ℝ) ^ 12) ^ (3 / 4 : ℝ) = (b : ℝ) ^ 9 := by
        calc
          ((b : ℝ) ^ 12) ^ (3 / 4 : ℝ) =
              (b : ℝ) ^ ((12 : ℕ) * (3 / 4 : ℝ)) :=
            (Real.rpow_natCast_mul (by positivity) 12 _).symm
          _ = (b : ℝ) ^ (9 : ℝ) := by norm_num
          _ = (b : ℝ) ^ 9 := Real.rpow_natCast _ _
      by_cases hxC : x ≤ B * c
      · have hk : k ≤ n * c := by
          refine (Finset.card_le_card ?_).trans hmed
          intro p hp'
          have hh := Finset.mem_filter.mp hp'
          exact Finset.mem_filter.mpr ⟨hh.1, hh.2.trans hxC⟩
        have hh : k * w ≤ b ^ 6 := by
          have hwn : n * w ≤ b := by nlinarith
          calc
            k * w ≤ (n * c) * w :=
              Nat.mul_le_mul_right w hk
            _ = (n * w) * c := by ring
            _ ≤ b * c := Nat.mul_le_mul_right c hwn
            _ ≤ b ^ 6 := by
              change b * b ^ 4 ≤ b ^ 6
              calc
                b * b ^ 4 = b ^ 5 := by ring
                _ ≤ b ^ 6 := by
                  first
                  | exact Nat.pow_le_pow_right
                      (by omega) (by decide)
                  | exact pow_le_pow_right₀
                      (by omega) (by decide)
                  | gcongr
        have hhR : (k : ℝ) * (w : ℝ) ≤ (b : ℝ) ^ 6 := by
          exact_mod_cast hh
        refine hhR.trans ?_
        rw [← hR1]
        apply Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
        exact_mod_cast hxB'
      · have hk : k ≤ n * (B + 2) :=
          (Finset.card_filter_le _ _).trans htotal
        have hh : k * w ≤ b ^ 9 := by
          have hBC : B + 2 ≤ 3 * B := by omega
          calc
            k * w ≤ (n * (B + 2)) * w :=
              Nat.mul_le_mul_right w hk
            _ = (w * n) * (B + 2) := by ring
            _ ≤ (w * n) * (3 * B) :=
              Nat.mul_le_mul_left _ hBC
            _ = (3 * w * n) * B := by ring
            _ ≤ b * B := Nat.mul_le_mul_right B hwb
            _ = b ^ 9 := by
              dsimp [B]
              ring
        have hhR : (k : ℝ) * (w : ℝ) ≤ (b : ℝ) ^ 9 := by
          exact_mod_cast hh
        refine hhR.trans ?_
        rw [← hR2]
        apply Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
        have hBC : B * c = b ^ 12 := by
          dsimp [B, c]
          ring
        have hx' : b ^ 12 ≤ x := by omega
        exact_mod_cast hx'

/-! SECTION 7: ASSEMBLE THE UNIVERSAL SET -/

noncomputable def shift (i : ℕ) : ℕ :=
  Classical.choose (sparse_stage i)

noncomputable def stagePrimes (i : ℕ) : Finset ℕ :=
  Classical.choose (Classical.choose_spec (sparse_stage i))

theorem stage_spec (i : ℕ) :
    0 < shift i ∧
    (∀ p ∈ stagePrimes i, p.Prime ∧ i < p) ∧
    (∀ P : Set ℕ, (↑(stagePrimes i) : Set ℕ) ⊆ P →
      IsTranslation (composedOf P) (i + 1) (shift i)) ∧
    ∀ x : ℕ,
      (((stagePrimes i).filter
        (fun p => p ≤ x)).card : ℝ) ≤
        (x : ℝ) ^ (3 / 4 : ℝ) / (weight i : ℝ) := by
  exact Classical.choose_spec
    (Classical.choose_spec (sparse_stage i))

def exceptional : Set ℕ :=
  {p | ∃ i : ℕ, p ∈ stagePrimes i}

theorem exceptional_prime :
    exceptional ⊆ {p : ℕ | p.Prime} := by
  intro p hp
  obtain ⟨i, hi⟩ := hp
  exact ((stage_spec i).2.1 p hi).1

theorem universal_translation
    (P : Set ℕ) (hP : exceptional ⊆ P) :
    HasTranslationProperty (composedOf P) := by
  intro n
  cases n with
  | zero =>
    exact ⟨1, by norm_num [IsTranslation]⟩
  | succ i =>
    refine ⟨shift i, (stage_spec i).2.2.1 P ?_⟩
    intro p hp
    exact hP ⟨i, hp⟩

theorem weight_sum (N : ℕ) :
    (∑ i ∈ range N, (1 : ℝ) / (weight i : ℝ)) ≤ 1 := by
  have h :
      (∑ i ∈ range N, (1 : ℝ) / (weight i : ℝ)) +
      (1 / 2 : ℝ) ^ N = 1 := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ]
      have hw :
          (1 : ℝ) / (weight N : ℝ) =
            (1 / 2 : ℝ) ^ (N + 1) := by
        simp [weight, div_pow]
      rw [hw, pow_succ]
      linarith
  have hh : 0 ≤ (1 / 2 : ℝ) ^ N := by positivity
  linarith

theorem exceptional_count (x : ℕ) :
    ((exceptional ∩ Set.Iic x).ncard : ℝ) ≤
      (x : ℝ) ^ (3 / 4 : ℝ) := by
  classical
  let U := (range (x + 1)).biUnion
    (fun i => (stagePrimes i).filter (fun p => p ≤ x))
  have he : (↑U : Set ℕ) = exceptional ∩ Set.Iic x := by
    ext p
    constructor
    · intro hp
      obtain ⟨i, hi, hip⟩ := Finset.mem_biUnion.mp hp
      have hf := Finset.mem_filter.mp hip
      exact ⟨⟨i, hf.1⟩, hf.2⟩
    · rintro ⟨⟨i, hi⟩, hpx⟩
      have hlt := ((stage_spec i).2.1 p hi).2
      have hpx' : p ≤ x := hpx
      apply Finset.mem_biUnion.mpr
      exact ⟨i, Finset.mem_range.mpr (by omega),
        Finset.mem_filter.mpr ⟨hi, hpx'⟩⟩
  rw [← he, Set.ncard_coe_finset]
  have hc :
      U.card ≤ ∑ i ∈ range (x + 1),
        ((stagePrimes i).filter (fun p => p ≤ x)).card :=
    Finset.card_biUnion_le
  calc
    (U.card : ℝ) ≤
        ∑ i ∈ range (x + 1),
          (((stagePrimes i).filter
            (fun p => p ≤ x)).card : ℝ) := by
      exact_mod_cast hc
    _ ≤ ∑ i ∈ range (x + 1),
        ((x : ℝ) ^ (3 / 4 : ℝ) / (weight i : ℝ)) := by
      exact Finset.sum_le_sum
        (fun i _ => (stage_spec i).2.2.2 x)
    _ = (x : ℝ) ^ (3 / 4 : ℝ) *
        ∑ i ∈ range (x + 1), (1 : ℝ) / (weight i : ℝ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      ring
    _ ≤ (x : ℝ) ^ (3 / 4 : ℝ) := by
      have hh := weight_sum (x + 1)
      have hn : 0 ≤ (x : ℝ) ^ (3 / 4 : ℝ) := by positivity
      nlinarith

/-! SECTION 8: BALANCED PRIME PARTITION -/

def evenPrimes : Set ℕ :=
  {p | p.Prime ∧ p.primeCounting' % 2 = 0}

def oddPrimes : Set ℕ :=
  {p | p.Prime ∧ p.primeCounting' % 2 = 1}

theorem parity_count (x r : ℕ) (hr : r ≤ 1) :
    x.primeCounting / 2 ≤
      ({p : ℕ | p.Prime ∧
        p.primeCounting' % 2 = r} ∩ Set.Iic x).ncard := by
  classical
  let F := (range (x.primeCounting / 2)).image
    (fun i => Nat.nth Nat.Prime (2 * i + r))
  have hInj :
      Function.Injective
        (fun i : ℕ => Nat.nth Nat.Prime (2 * i + r)) := by
    intro i j hij
    have hh :=
      (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective hij
    omega
  have hc : F.card = x.primeCounting / 2 := by
    dsimp [F]
    rw [Finset.card_image_of_injective _ hInj]
    simp
  have hs :
      (↑F : Set ℕ) ⊆
        ({p : ℕ | p.Prime ∧
          p.primeCounting' % 2 = r} ∩ Set.Iic x) := by
    intro p hp
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
    have hi' := Finset.mem_range.mp hi
    refine ⟨⟨Nat.prime_nth_prime _, ?_⟩, ?_⟩
    · rw [Nat.primeCounting'_nth_eq]
      omega
    · have hh : 2 * i + r < Nat.count Nat.Prime (x + 1) := by
        change 2 * i + r < x.primeCounting
        omega
      have hlt := Nat.nth_lt_of_lt_count hh
      change Nat.nth Nat.Prime (2 * i + r) ≤ x
      omega
  have hm := Set.ncard_le_ncard hs
    ((Set.finite_Iic x).subset (by
      intro p hp
      exact hp.2))
  rw [Set.ncard_coe_finset, hc] at hm
  exact hm

/-! SECTION 9: CHEBYSHEV DOMINATES THE EXCEPTIONAL SET -/

theorem exceptional_negligible :
    ∀ᶠ x : ℕ in atTop,
      16 * ((exceptional ∩ Set.Iic x).ncard : ℝ) ≤
        (x.primeCounting : ℝ) := by
  have hc : 0 < Real.log 2 / 16 := by positivity
  have hlog :
      ∀ᶠ x : ℝ in atTop,
        ‖Real.log x‖ ≤
          (Real.log 2 / 16) * ‖x ^ (1 / 4 : ℝ)‖ :=
    (isLittleO_log_rpow_atTop
      (by norm_num : 0 < (1 / 4 : ℝ))).bound hc
  have hlogN :=
    (tendsto_natCast_atTop_atTop
      (R := ℝ)).eventually hlog
  filter_upwards [hlogN, eventually_ge_atTop (4 : ℕ)] with x hx hx4
  have hxR : 0 < (x : ℝ) := by positivity
  have hx1 : 1 < (x : ℝ) := by exact_mod_cast (by omega : 1 < x)
  have hl : 0 < Real.log (x : ℝ) := Real.log_pos hx1
  have hr : 0 ≤ (x : ℝ) ^ (1 / 4 : ℝ) := by positivity
  rw [Real.norm_of_nonneg hl.le, Real.norm_of_nonneg hr] at hx
  have hpow :
      (x : ℝ) ^ (3 / 4 : ℝ) *
      (x : ℝ) ^ (1 / 4 : ℝ) = x := by
    rw [← Real.rpow_add hxR]
    norm_num
  have hD := exceptional_count x
  have hm :
      ((exceptional ∩ Set.Iic x).ncard : ℝ) *
        Real.log (x : ℝ) ≤
          Real.log 2 / 16 * x := by
    calc
      ((exceptional ∩ Set.Iic x).ncard : ℝ) *
          Real.log (x : ℝ) ≤
        (x : ℝ) ^ (3 / 4 : ℝ) *
          Real.log (x : ℝ) :=
        mul_le_mul_of_nonneg_right hD hl.le
      _ ≤ (x : ℝ) ^ (3 / 4 : ℝ) *
          ((Real.log 2 / 16) *
          (x : ℝ) ^ (1 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_left hx (by positivity)
      _ = Real.log 2 / 16 *
          ((x : ℝ) ^ (3 / 4 : ℝ) *
           (x : ℝ) ^ (1 / 4 : ℝ)) := by ring
      _ = Real.log 2 / 16 * x := by rw [hpow]
  have hcheb := Chebyshev.pi_ge_of_four_le hx4
  have hcheb' :=
    (div_le_iff₀ hl).1 hcheb
  apply le_of_mul_le_mul_right _ hl
  nlinarith

/-! SECTION 10: EXACT GOOGLE DEEPMIND TARGET -/

theorem erdos_675 :
    ∃ P : Set ℕ, P ⊆ {p : ℕ | p.Prime} ∧
      (fun x : ℕ ↦ (x : ℝ) / Real.log x) =O[atTop]
        (fun x ↦ ((P ∩ Set.Iic x).ncard : ℝ)) ∧
      (fun x : ℕ ↦ (x : ℝ) / Real.log x) =O[atTop]
        (fun x ↦
          ((({p : ℕ | p.Prime} \ P) ∩ Set.Iic x).ncard : ℝ)) ∧
      HasTranslationProperty (composedOf P) := by
  classical
  let P := evenPrimes ∪ exceptional
  let Q := {p : ℕ | p.Prime} \ P
  have hp : P ⊆ {p : ℕ | p.Prime} := by
    intro p hp
    rcases hp with he | hd
    · exact he.1
    · exact exceptional_prime hd
  have hsmall := exceptional_negligible
  have hpi8 :
      ∀ᶠ x : ℕ in atTop, 8 ≤ x.primeCounting :=
    Nat.tendsto_primeCounting.eventually_ge_atTop 8
  have hbalanced :
      ∀ᶠ x : ℕ in atTop,
        (x.primeCounting : ℝ) ≤
          4 * ((P ∩ Set.Iic x).ncard : ℝ) ∧
        (x.primeCounting : ℝ) ≤
          4 * ((Q ∩ Set.Iic x).ncard : ℝ) := by
    filter_upwards [hsmall, hpi8] with x hd h8
    have he := parity_count x 0 (by omega)
    have ho := parity_count x 1 (by omega)
    change x.primeCounting / 2 ≤
      (evenPrimes ∩ Set.Iic x).ncard at he
    change x.primeCounting / 2 ≤
      (oddPrimes ∩ Set.Iic x).ncard at ho
    have hem :
        (evenPrimes ∩ Set.Iic x).ncard ≤
          (P ∩ Set.Iic x).ncard := by
      apply Set.ncard_le_ncard
      · intro p hp'
        exact ⟨Or.inl hp'.1, hp'.2⟩
      · exact (Set.finite_Iic x).subset
          (fun _ h => h.2)
    let O := oddPrimes ∩ Set.Iic x
    let D := exceptional ∩ Set.Iic x
    have hos : O \ D ⊆ Q ∩ Set.Iic x := by
      intro p hp'
      have hodd : p ∈ oddPrimes := hp'.1.1
      have hpx : p ≤ x := hp'.1.2
      refine ⟨⟨hodd.1, ?_⟩, hpx⟩
      intro hP
      rcases hP with hev | hD
      · have h0 := hev.2
        have h1 := hodd.2
        omega
      · exact hp'.2 ⟨hD, hpx⟩
    have hOD :=
      Set.ncard_le_ncard_sdiff_add_ncard O D
        ((Set.finite_Iic x).subset (fun _ h => h.2))
    have hQ := Set.ncard_le_ncard hos
      ((Set.finite_Iic x).subset (fun _ h => h.2))
    have hPnat :
        x.primeCounting ≤ 4 * (P ∩ Set.Iic x).ncard := by
      omega
    have hdNat :
        16 * D.ncard ≤ x.primeCounting := by
      exact_mod_cast hd
    have hho : x.primeCounting / 2 ≤ O.ncard := ho
    have hQnat :
        x.primeCounting ≤ 4 * (Q ∩ Set.Iic x).ncard := by
      omega
    exact ⟨by exact_mod_cast hPnat,
      by exact_mod_cast hQnat⟩
  have hlog2 : 0 < Real.log 2 := by positivity
  have hbigP :
      (fun x : ℕ => (x : ℝ) / Real.log x) =O[atTop]
        (fun x => ((P ∩ Set.Iic x).ncard : ℝ)) := by
    apply Asymptotics.IsBigO.of_bound (4 / Real.log 2)
    filter_upwards [hbalanced, eventually_ge_atTop (4 : ℕ)]
      with x hx h4
    have hl : 0 < Real.log (x : ℝ) := by
      apply Real.log_pos
      exact_mod_cast (by omega : 1 < x)
    have hh := Chebyshev.pi_ge_of_four_le h4
    have hmul :
        ((x : ℝ) / Real.log x) * Real.log 2 ≤
          (x.primeCounting : ℝ) := by
      calc
        ((x : ℝ) / Real.log x) * Real.log 2 =
            (x : ℝ) * Real.log 2 / Real.log x := by ring
        _ ≤ _ := hh
    rw [Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (by positivity)]
    have hh' :
        (x : ℝ) / Real.log x ≤
          (4 * ((P ∩ Set.Iic x).ncard : ℝ)) /
            Real.log 2 := by
      apply (le_div_iff₀ hlog2).2
      exact hmul.trans hx.1
    convert hh' using 1 <;> ring
  have hbigQ :
      (fun x : ℕ => (x : ℝ) / Real.log x) =O[atTop]
        (fun x => ((Q ∩ Set.Iic x).ncard : ℝ)) := by
    apply Asymptotics.IsBigO.of_bound (4 / Real.log 2)
    filter_upwards [hbalanced, eventually_ge_atTop (4 : ℕ)]
      with x hx h4
    have hl : 0 < Real.log (x : ℝ) := by
      apply Real.log_pos
      exact_mod_cast (by omega : 1 < x)
    have hh := Chebyshev.pi_ge_of_four_le h4
    have hmul :
        ((x : ℝ) / Real.log x) * Real.log 2 ≤
          (x.primeCounting : ℝ) := by
      calc
        ((x : ℝ) / Real.log x) * Real.log 2 =
            (x : ℝ) * Real.log 2 / Real.log x := by ring
        _ ≤ _ := hh
    rw [Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (by positivity)]
    have hh' :
        (x : ℝ) / Real.log x ≤
          (4 * ((Q ∩ Set.Iic x).ncard : ℝ)) /
            Real.log 2 := by
      apply (le_div_iff₀ hlog2).2
      exact hmul.trans hx.2
    convert hh' using 1 <;> ring
  refine ⟨P, hp, hbigP, hbigQ, ?_⟩
  apply universal_translation P
  intro p hp'
  exact Or.inr hp'

theorem universal_sparse_extension :
    ∃ D : Set ℕ,
      D ⊆ {p : ℕ | p.Prime} ∧
      (∀ x : ℕ,
        ((D ∩ Set.Iic x).ncard : ℝ) ≤
          (x : ℝ) ^ (3 / 4 : ℝ)) ∧
      (∀ P : Set ℕ, D ⊆ P →
        HasTranslationProperty (composedOf P)) := by
  exact ⟨exceptional, exceptional_prime,
    exceptional_count, universal_translation⟩

end Erdos675Exact

#print axioms Erdos675Exact.factorial_translation
#print axioms Erdos675Exact.unique_large_residue
#print axioms Erdos675Exact.medium_averaging
#print axioms Erdos675Exact.largeFactors_bound
#print axioms Erdos675Exact.finite_stage
#print axioms Erdos675Exact.sparse_stage
#print axioms Erdos675Exact.universal_translation
#print axioms Erdos675Exact.exceptional_count
#print axioms Erdos675Exact.exceptional_negligible
#print axioms Erdos675Exact.erdos_675

#print axioms Erdos675Exact.universal_sparse_extension
