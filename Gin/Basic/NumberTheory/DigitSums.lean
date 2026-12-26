module

public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Factorization.Defs
public import Mathlib.Data.Nat.Nth
public import Mathlib.Data.Nat.PrimeFin

/-! # Sums that determine their coefficients

A sum of distinct powers `b ^ (-i)` with natural coefficients less than `b` determines the coefficients,
which are its digits in the base `b`. A sum of logarithms of distinct primes determines its natural
coefficients, whatever their size, by unique factorization. -/

@[expose] public section

open Finset

/-- The digits in the base `b` are unique. -/
theorem Nat.digits_unique {b : ℕ} : ∀ {M : ℕ} {c c' : ℕ → ℕ}, (∀ i, c i < b) → (∀ i, c' i < b) →
    ∑ i ∈ range M, c i * b ^ i = ∑ i ∈ range M, c' i * b ^ i → ∀ i < M, c i = c' i
  | 0, _, _, _, _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | M + 1, c, c', hc, hc', h, i, hi => by
    have key : ∀ e : ℕ → ℕ, ∑ i ∈ range (M + 1), e i * b ^ i =
        b * (∑ i ∈ range M, e (i + 1) * b ^ i) + e 0 := fun e => by
      rw [sum_range_succ', mul_sum]
      simp only [pow_zero, mul_one, pow_succ]
      congr 1
      exact sum_congr rfl fun i _ => by ring
    rw [key, key] at h
    have h0 : c 0 = c' 0 := by
      have := congrArg (· % b) h
      simpa [Nat.mul_add_mod, Nat.mod_eq_of_lt (hc 0), Nat.mod_eq_of_lt (hc' 0)] using this
    rcases i with _ | i
    · exact h0
    · rw [h0] at h
      have hb : 0 < b := (Nat.zero_le _).trans_lt (hc 0)
      exact Nat.digits_unique (c := fun i => c (i + 1)) (c' := fun i => c' (i + 1))
        (fun i => hc _) (fun i => hc' _) (Nat.eq_of_mul_eq_mul_left hb (Nat.add_right_cancel h)) i
        (by omega)

namespace Finsupp

variable {α : Type*} {Z : α → ℕ}

/-- A finite sum of distinct powers `b ^ (-Z x)` with coefficients less than `b` determines the
coefficients. -/
theorem eq_of_sum_mul_inv_pow_eq (hZ : Function.Injective Z) {b : ℕ} {a a' : α →₀ ℕ}
    (ha : ∀ x, a x < b) (ha' : ∀ x, a' x < b)
    (h : (a.sum fun x k => (k : ℝ) * ((b : ℝ) ^ Z x)⁻¹) =
      a'.sum fun x k => (k : ℝ) * ((b : ℝ) ^ Z x)⁻¹) : a = a' := by
  classical
  rcases isEmpty_or_nonempty α with hα | ⟨⟨x₀⟩⟩
  · exact Finsupp.ext fun x => hα.elim x
  have hb : 0 < b := (Nat.zero_le _).trans_lt (ha x₀)
  have hb' : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  -- A bound for the exponents.
  obtain ⟨M, hM⟩ : ∃ M, ∀ x ∈ a.support ∪ a'.support, Z x < M :=
    ⟨(a.support ∪ a'.support).sup Z + 1, fun x hx => Nat.lt_succ_of_le (le_sup (f := Z) hx)⟩
  -- The digits, from the last one.
  let dig : (α →₀ ℕ) → ℕ → ℕ := fun e i => Function.extend Z e 0 (M - 1 - i)
  have hdig : ∀ e : α →₀ ℕ, (∀ x, e x < b) → ∀ i, dig e i < b := fun e he i => by
    by_cases hi : ∃ x, Z x = M - 1 - i
    · obtain ⟨x, hx⟩ := hi
      change Function.extend Z e 0 (M - 1 - i) < b
      rw [← hx, hZ.extend_apply]
      exact he x
    · change Function.extend Z e 0 (M - 1 - i) < b
      rw [Function.extend_apply' _ _ _ hi]
      exact hb
  have hsum : ∀ e : α →₀ ℕ, (∀ x ∈ e.support, Z x < M) →
      (b : ℝ) ^ (M - 1) * (e.sum fun x k => (k : ℝ) * ((b : ℝ) ^ Z x)⁻¹) =
        ((∑ i ∈ range M, dig e i * b ^ i : ℕ) : ℝ) := fun e he => by
    rw [Finsupp.sum, Finset.mul_sum, ← sum_range_reflect (fun i => dig e i * b ^ i)]
    push_cast
    have h1 : ∀ x ∈ e.support, (b : ℝ) ^ (M - 1) * ((e x : ℝ) * ((b : ℝ) ^ Z x)⁻¹) =
        (Function.extend Z e 0 (Z x) : ℕ) * (b : ℝ) ^ (M - 1 - Z x) := fun x hx => by
      have hx' : Z x ≤ M - 1 := Nat.le_sub_one_of_lt (he x hx)
      rw [hZ.extend_apply, ← Nat.sub_add_cancel hx', pow_add, Nat.add_sub_cancel]
      field_simp
    rw [Finset.sum_congr rfl h1,
      ← sum_image (f := fun i => (Function.extend Z e 0 i : ℕ) * (b : ℝ) ^ (M - 1 - i))
        (g := Z) fun x _ y _ hxy => hZ hxy]
    refine (sum_subset (fun i hi => ?_) fun i hi hi' => ?_).trans
      (Finset.sum_congr rfl fun i hi => ?_)
    · obtain ⟨x, hx, rfl⟩ := mem_image.mp hi
      exact mem_range.mpr (he x hx)
    · by_cases h : ∃ x, Z x = i
      · obtain ⟨x, rfl⟩ := h
        have : e x = 0 := by
          by_contra hne
          exact hi' (mem_image_of_mem Z (Finsupp.mem_support_iff.mpr hne))
        rw [hZ.extend_apply, this, Nat.cast_zero, zero_mul]
      · rw [Function.extend_apply' _ _ _ h]
        simp
    · have hi := mem_range.mp hi
      have h2 : M - 1 - (M - 1 - i) = i := by omega
      simp only [dig, h2]
  have h1 := hsum a fun x hx => hM x (mem_union_left _ hx)
  rw [h, hsum a' fun x hx => hM x (mem_union_right _ hx)] at h1
  have h2 := Nat.digits_unique (hdig a' ha') (hdig a ha) (Nat.cast_injective h1)
  ext x
  by_cases hx : x ∈ a.support ∪ a'.support
  · have hx' := hM x hx
    have h3 := h2 (M - 1 - Z x) (by omega)
    have h4 : M - 1 - (M - 1 - Z x) = Z x := by omega
    simp only [dig, h4, hZ.extend_apply] at h3
    exact h3.symm
  · rw [mem_union, not_or, Finsupp.notMem_support_iff, Finsupp.notMem_support_iff] at hx
    rw [hx.1, hx.2]

/-- A finite sum of logarithms of distinct primes with natural coefficients determines the
coefficients. -/
theorem eq_of_sum_mul_log_prime_eq (hZ : Function.Injective Z) {a a' : α →₀ ℕ}
    (h : (a.sum fun x k => (k : ℝ) * Real.log (Nat.nth Nat.Prime (Z x))) =
      a'.sum fun x k => (k : ℝ) * Real.log (Nat.nth Nat.Prime (Z x))) : a = a' := by
  classical
  have hp : ∀ i, (Nat.nth Nat.Prime i).Prime := fun i =>
    Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i
  have hinj : Function.Injective fun x => Nat.nth Nat.Prime (Z x) :=
    (Nat.nth_injective Nat.infinite_setOfPred_prime).comp hZ
  have key : ∀ e : α →₀ ℕ, (e.sum fun x k => (k : ℝ) * Real.log (Nat.nth Nat.Prime (Z x))) =
      Real.log ((e.mapDomain fun x => Nat.nth Nat.Prime (Z x)).prod fun p k => p ^ k : ℕ) :=
    fun e => by
      rw [Finsupp.prod_mapDomain_index_inj hinj, Finsupp.prod, Nat.cast_prod, Real.log_prod]
      · exact Finset.sum_congr rfl fun x _ => by rw [Nat.cast_pow, Real.log_pow]
      · exact fun x _ => Nat.cast_ne_zero.mpr (pow_ne_zero _ (hp _).ne_zero)
  have hpos : ∀ e : α →₀ ℕ,
      ((e.mapDomain fun x => Nat.nth Nat.Prime (Z x)).prod fun p k => p ^ k) ≠ 0 := fun e => by
    rw [Finsupp.prod_mapDomain_index_inj hinj]
    exact Finset.prod_ne_zero_iff.mpr fun x _ => pow_ne_zero _ (hp _).ne_zero
  rw [key, key] at h
  have h1 := Nat.cast_injective (Real.log_injOn_pos
    (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (hpos a)))
    (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (hpos a'))) h)
  have hprime : ∀ e : α →₀ ℕ, ∀ p ∈ (e.mapDomain fun x => Nat.nth Nat.Prime (Z x)).support,
      p.Prime := fun e p hp' => by
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hp')
    exact hp _
  have h2 := congrArg Nat.factorization h1
  rw [Nat.factorization_prod_pow_eq_self (hprime a),
    Nat.factorization_prod_pow_eq_self (hprime a')] at h2
  exact Finsupp.mapDomain_injective hinj h2

end Finsupp
