module

public import Gin.Preliminaries

/-! # Section 3: multisets and rooted subtrees -/

@[expose] public section

namespace Gin

open Finset

universe u v w

/-- **Definition 1** (`def:multiset`). A finite multiset is a pair `(S, m)` of a finite set `S`, its
underlying set, and a multiplicity `m x ≥ 1` for each `x ∈ S`. -/
theorem definition1 {𝒳 : Type u} [DecidableEq 𝒳] (S : Finset 𝒳) (m : 𝒳 → ℕ)
    (hm : ∀ x ∈ S, 1 ≤ m x) : ∃! X : Multiset 𝒳, X.toFinset = S ∧ ∀ x ∈ S, X.count x = m x := by
  have hcount : ∀ y, (∑ x ∈ S, Multiset.replicate (m x) x).count y = if y ∈ S then m y else 0 :=
    fun y => by
      rw [Multiset.count_sum']
      simp only [Multiset.count_replicate]
      rw [Finset.sum_ite_eq' S y m]
  refine ⟨∑ x ∈ S, Multiset.replicate (m x) x, ⟨?_, fun x hx => by rw [hcount, ite_eq_left hx]⟩, ?_⟩
  · ext y
    rw [Multiset.mem_toFinset, ← Multiset.count_pos, hcount]
    split_ifs with hy
    · exact ⟨fun _ => hy, fun _ => hm y hy⟩
    · simp [hy]
  · rintro X ⟨rfl, hX⟩
    ext y
    rw [hcount]
    split_ifs with hy
    · exact hX y hy
    · exact Multiset.count_eq_zero.mpr fun h => hy (Multiset.mem_toFinset.mpr h)

/-- The multiset `(S, k · m)` of Section 5.3 is `k • X`, for `X = (S, m)`. -/
theorem nsmul_eq_iff {𝒳 : Type u} [DecidableEq 𝒳] {k : ℕ} (hk : 1 ≤ k) {X Y : Multiset 𝒳} :
    Y = k • X ↔ Y.toFinset = X.toFinset ∧ ∀ x ∈ X.toFinset, Y.count x = k * X.count x := by
  constructor
  · rintro rfl
    exact ⟨Multiset.toFinset_nsmul X k (by omega), fun x _ => Multiset.count_nsmul x k X⟩
  · rintro ⟨h1, h2⟩
    ext x
    rw [Multiset.count_nsmul]
    by_cases hx : x ∈ X.toFinset
    · exact h2 x hx
    · have hy : x ∉ Y.toFinset := h1 ▸ hx
      rw [Multiset.count_eq_zero.mpr fun h => hx (Multiset.mem_toFinset.mpr h),
        Multiset.count_eq_zero.mpr fun h => hy (Multiset.mem_toFinset.mpr h), mul_zero]

/-- The rooted trees of height `k` with node features in `𝒳`: the feature of the root and the multiset of
the subtrees of height `k - 1` at its children. -/
def Subtree (𝒳 : Type u) : ℕ → Type u
  | 0 => 𝒳
  | k + 1 => 𝒳 × Multiset (Subtree 𝒳 k)

variable {V : Type v} {V' : Type w} [Fintype V] [Fintype V'] {𝒳 : Type u}

/-- The subtree structure of height `k` rooted at the node `v`: its children are the neighbors of `v`, with
their subtree structures of height `k - 1`. -/
noncomputable def subtree (G : SimpleGraph V) (x : V → 𝒳) : ∀ k, V → Subtree 𝒳 k
  | 0 => x
  | k + 1 => fun v => (x v, nbhd G (subtree G x k) v)

variable {G : SimpleGraph V} {x : V → 𝒳} {G' : SimpleGraph V'} {x' : V' → 𝒳}

theorem subtree_succ_eq_iff {k : ℕ} {v : V} {v' : V'} :
    subtree G x (k + 1) v = subtree G' x' (k + 1) v' ↔
      x v = x' v' ∧ nbhd G (subtree G x k) v = nbhd G' (subtree G' x' k) v' :=
  Prod.mk_inj

/-- The subtree structure of height `k + 1` determines that of height `k`. -/
theorem subtree_eq_of_succ (k : ℕ) (v : V) (v' : V')
    (h : subtree G x (k + 1) v = subtree G' x' (k + 1) v') :
    subtree G x k v = subtree G' x' k v' := by
  induction k generalizing v v' with
  | zero => exact (subtree_succ_eq_iff.mp h).1
  | succ k ih =>
    obtain ⟨h1, h2⟩ := subtree_succ_eq_iff.mp h
    exact subtree_succ_eq_iff.mpr ⟨h1, nbhd_eq_nbhd ih h2⟩

/-- **Sections 2 and 3, the labels and the subtrees** (`gin:subtrees`). Two nodes have the same label after
`k` iterations of the Weisfeiler–Lehman test if and only if they have the same rooted subtree structure of
height `k`. -/
theorem label_eq_iff_subtree_eq (T : WLTest 𝒳) (k : ℕ) (v : V) (v' : V') :
    T.label G x k v = T.label G' x' k v' ↔ subtree G x k v = subtree G' x' k v' := by
  induction k generalizing v v' with
  | zero => exact T.init_injective.eq_iff
  | succ k ih =>
    rw [T.label_succ_eq_iff, ih]
    constructor
    · rintro ⟨h1, h2⟩
      refine subtree_succ_eq_iff.mpr ⟨?_, nbhd_eq_nbhd (fun u u' => (ih u u').mp) h2⟩
      cases k with
      | zero => exact h1
      | succ k => exact (subtree_succ_eq_iff.mp h1).1
    · intro h
      exact ⟨subtree_eq_of_succ k v v' h,
        nbhd_eq_nbhd (fun u u' => (ih u u').mpr) (subtree_succ_eq_iff.mp h).2⟩

open Classical in
/-- **Section 2, the subtree kernel** (`gin:kernel-subtrees`). The Weisfeiler–Lehman subtree kernel counts
the pairs of nodes with the same rooted subtree, for each height: its features are the counts of the
different rooted subtrees. -/
theorem kernel_eq_card_subtree (T : WLTest 𝒳) (K : ℕ) :
    T.kernel K G x G' x' =
      ∑ k ∈ range (K + 1), #{p : V × V' | subtree G x k p.1 = subtree G' x' k p.2} :=
  sum_congr rfl fun k _ => congrArg card (filter_congr fun p _ =>
    label_eq_iff_subtree_eq T k p.1 p.2)

end Gin
