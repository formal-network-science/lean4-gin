module

public import Gin.Basic.Algebra.EqualSums
public import Gin.Powerful.Mlp
public import Mathlib.Data.Fintype.BigOperators

/-! # Section 4: what perceptrons with ReLU cannot do

A multi-layer perceptron with rectified linear units has a fixed size. On the natural numbers it is
eventually a polynomial of degree at most one, so that it is not the function `f` of Lemma 5 on the set of the
natural numbers, and a Graph Isomorphism Network with such perceptrons is not as powerful as the
Weisfeiler–Lehman test on all graphs. -/

@[expose] public section

namespace Gin

open Finset Matrix Filter Polynomial

universe u

/-- On the large natural numbers, each coordinate is a polynomial of degree at most `D`. -/
def EventuallyPoly (D : ℕ) {n : ℕ} (F : ℕ → Fin n → ℝ) : Prop :=
  ∃ P : Fin n → ℝ[X], (∀ i, (P i).natDegree ≤ D) ∧ ∀ᶠ s : ℕ in atTop, ∀ i, F s i = (P i).eval (s : ℝ)

namespace EventuallyPoly

variable {D : ℕ} {n : ℕ} {F : ℕ → Fin n → ℝ}

theorem const (D : ℕ) (a : Fin n → ℝ) : EventuallyPoly D fun _ => a :=
  ⟨fun i => C (a i), fun _ => (natDegree_C _).trans_le (Nat.zero_le D),
    Eventually.of_forall fun _ _ => (eval_C).symm⟩

theorem mono {D' : ℕ} (hF : EventuallyPoly D F) (h : D ≤ D') : EventuallyPoly D' F := by
  obtain ⟨P, hP, hF⟩ := hF
  exact ⟨P, fun i => (hP i).trans h, hF⟩

theorem affine {l : ℕ} (hF : EventuallyPoly D F) (W : Matrix (Fin l) (Fin n) ℝ) (b : Fin l → ℝ) :
    EventuallyPoly D fun s => W *ᵥ F s + b := by
  obtain ⟨P, hP, hF⟩ := hF
  refine ⟨fun i => ∑ j, C (W i j) * P j + C (b i), fun i => ?_, ?_⟩
  · refine natDegree_add_le_of_degree_le (natDegree_sum_le_of_forall_le _ _ fun j _ => ?_)
      ((natDegree_C _).trans_le (Nat.zero_le D))
    exact (natDegree_C_mul_le _ _).trans (hP j)
  · filter_upwards [hF] with s hs i
    simp only [Pi.add_apply, mulVec, dotProduct, hs, eval_add, Polynomial.eval_finsetSum, eval_mul, eval_C]

theorem relu (hF : EventuallyPoly D F) : EventuallyPoly D fun s => relu (F s) := by
  classical
  obtain ⟨P, hP, hF⟩ := hF
  let p : Fin n → Prop := fun i => ∀ᶠ s : ℕ in atTop, 0 ≤ (P i).eval (s : ℝ)
  refine ⟨fun i => if p i then P i else 0, fun i => ?_, ?_⟩
  · dsimp only
    split_ifs
    · exact hP i
    · exact natDegree_zero.trans_le (Nat.zero_le D)
  · have h : ∀ i, ∀ᶠ s : ℕ in atTop,
        max 0 ((P i).eval (s : ℝ)) = (if p i then P i else 0).eval (s : ℝ) := fun i => by
      by_cases hi : p i
      · filter_upwards [hi] with s hs
        rw [ite_eq_left hi, max_eq_right hs]
      · filter_upwards [((P i).eventually_nonneg_or_nonpos).resolve_left hi] with s hs
        rw [ite_eq_right hi, max_eq_left hs, eval_zero]
    filter_upwards [hF, eventually_all.mpr h] with s hs hs' i
    rw [Gin.relu, hs i, hs' i]

/-- The product with an affine function of the argument. -/
theorem smul (hF : EventuallyPoly D F) (c : ℝ) : EventuallyPoly (D + 1) fun s => ((s : ℝ) + c) • F s := by
  obtain ⟨P, hP, hF⟩ := hF
  refine ⟨fun i => (X + C c) * P i, fun i => ?_, ?_⟩
  · refine natDegree_mul_le.trans ?_
    rw [natDegree_X_add_C, add_comm]
    exact Nat.add_le_add_right (hP i) 1
  · filter_upwards [hF] with s hs i
    simp only [Pi.smul_apply, smul_eq_mul, hs, eval_mul, eval_add, eval_X, eval_C]

end EventuallyPoly

theorem IsMLP.eventuallyPoly {D m n : ℕ} {F : (Fin m → ℝ) → Fin n → ℝ} (hF : IsMLP F) :
    ∀ {G : ℕ → Fin m → ℝ}, EventuallyPoly D G → EventuallyPoly D fun s => F (G s) := by
  induction hF with
  | affine W b => exact fun hG => hG.affine W b
  | layer W b _ ih => exact fun hG => ih (hG.affine W b).relu

/-- **Section 4.1, the limit of ReLU** (`gin:relu-limit`). No multi-layer perceptron with rectified linear
units, whatever its size, is the function `f` of Lemma 5 or of Corollary 6 on the natural numbers: its sums
over `{s, s + 3}` and `{s + 1, s + 2}` are equal, for every large `s`. -/
theorem IsMLP.not_injective_sum {n : ℕ} {f : (Fin 1 → ℝ) → Fin n → ℝ} (hf : IsMLP f) :
    ∃ X₁ X₂ : Multiset ℕ, X₁.card = 2 ∧ X₂.card = 2 ∧ X₁ ≠ X₂ ∧
      sumPool (fun s : ℕ => f fun _ => (s : ℝ)) X₁ = sumPool (fun s : ℕ => f fun _ => (s : ℝ)) X₂ := by
  obtain ⟨P, hP, h⟩ := hf.eventuallyPoly (D := 1) (G := fun s _ => (s : ℝ))
    ⟨fun _ => X, fun _ => natDegree_X_le, Eventually.of_forall fun s _ => eval_X.symm⟩
  obtain ⟨M, hM⟩ := eventually_atTop.mp h
  refine ⟨{M, M + 3}, {M + 1, M + 2}, rfl, rfl, fun heq => ?_, ?_⟩
  · have h0 : M ∈ ({M + 1, M + 2} : Multiset ℕ) := heq ▸ Multiset.mem_cons_self _ _
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at h0
    omega
  · ext i
    have hs : ∀ s ≥ M, f (fun _ => (s : ℝ)) i = (P i).coeff 1 * s + (P i).coeff 0 := fun s hs => by
      refine (hM s hs i).trans ?_
      conv_lhs => rw [eq_X_add_C_of_natDegree_le_one (hP i)]
      simp
    simp only [sumPool, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
      Multiset.sum_cons, Multiset.sum_singleton, Pi.add_apply]
    rw [hs M le_rfl, hs (M + 3) (by omega), hs (M + 1) (by omega), hs (M + 2) (by omega)]
    push_cast
    ring

/-! ### Graphs of any size -/

/-- The disjoint union of complete graphs with the numbers of nodes in the list `l`. -/
def cliques (l : List ℕ) : SimpleGraph (Σ j : Fin l.length, Fin (l.get j)) where
  Adj u v := u.1 = v.1 ∧ u ≠ v
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2 rfl⟩

instance (l : List ℕ) : DecidableRel (cliques l).Adj := fun _ _ =>
  inferInstanceAs (Decidable (_ ∧ _))

theorem card_cliques_adj (l : List ℕ) (v : Σ j : Fin l.length, Fin (l.get j)) :
    #{u | (cliques l).Adj v u} + 1 = l.get v.1 := by
  have h : insert v ({u | (cliques l).Adj v u} : Finset _) =
      (univ : Finset (Fin (l.get v.1))).map (Function.Embedding.sigmaMk v.1) := by
    ext ⟨j, a⟩
    obtain ⟨i, b⟩ := v
    rw [Finset.mem_insert, Finset.mem_filter, Finset.mem_map]
    simp only [Finset.mem_univ, true_and, Function.Embedding.sigmaMk_apply]
    constructor
    · rintro (h | h)
      · exact ⟨b, h.symm⟩
      · obtain rfl : i = j := h.1
        exact ⟨a, rfl⟩
    · rintro ⟨c, hc⟩
      obtain rfl : i = j := congrArg Sigma.fst hc
      exact (em ((⟨i, a⟩ : Σ j : Fin l.length, Fin (l.get j)) = ⟨i, b⟩)).imp_right
        fun h => ⟨rfl, fun h' => h h'.symm⟩
  rw [← card_insert_of_notMem (s := ({u | (cliques l).Adj v u} : Finset _)) (a := v)
    (fun hv => (Finset.mem_filter.mp hv).2.2 rfl), h, card_map, card_univ, Fintype.card_fin]

/-- The feature of a node of a complete graph with `s` nodes, when all the inputs are `a`. -/
def cliqueFeature {d : ℕ → ℕ} (ε : ℕ → ℝ) (mlp : ∀ k, (Fin (d k) → ℝ) → Fin (d (k + 1)) → ℝ)
    (a : Fin (d 0) → ℝ) : ∀ k, ℕ → Fin (d k) → ℝ
  | 0, _ => a
  | k + 1, s => mlp k (((s : ℝ) + ε k) • cliqueFeature ε mlp a k s)

variable {d : ℕ → ℕ} (ε : ℕ → ℝ) (mlp : ∀ k, (Fin (d k) → ℝ) → Fin (d (k + 1)) → ℝ) (a : Fin (d 0) → ℝ)

theorem feature_cliques (l : List ℕ) (k : ℕ) (v : Σ j : Fin l.length, Fin (l.get j)) :
    (gin ε mlp).feature (cliques l) (fun _ => a) k v = cliqueFeature ε mlp a k (l.get v.1) := by
  induction k generalizing v with
  | zero => rfl
  | succ k ih =>
    change mlp k ((1 + ε k) • _ + (nbhd (cliques l) _ v).sum) = mlp k _
    rw [sum_nbhd, sum_congr rfl fun u hu => (ih u).trans
      (show _ = cliqueFeature ε mlp a k (l.get v.1) by rw [((Finset.mem_filter.mp hu).2.1 : v.1 = u.1)]),
      sum_const, ih v, ← Nat.cast_smul_eq_nsmul ℝ, ← add_smul]
    congr 2
    have := congrArg (Nat.cast (R := ℝ)) (card_cliques_adj l v)
    push_cast at this
    linarith

theorem ginEmbed_cliques (l : List ℕ) (K : ℕ) (k : Fin (K + 1)) (i : Fin (d k)) :
    ginEmbed ε mlp K (cliques l) (fun _ => a) k i =
      (l.map fun s : ℕ => (s : ℝ) * cliqueFeature ε mlp a k s i).sum := by
  rw [ginEmbed, Finset.sum_apply, Fintype.sum_sigma, ← Fin.sum_univ_fun_getElem]
  refine sum_congr rfl fun j _ => ?_
  simp only [feature_cliques, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rfl

theorem eventuallyPoly_cliqueFeature (hmlp : ∀ k, IsMLP (mlp k)) (k : ℕ) :
    EventuallyPoly k (cliqueFeature ε mlp a k) := by
  induction k with
  | zero => exact .const 0 a
  | succ k ih => exact (hmlp k).eventuallyPoly (ih.smul (ε k))

/-- **Section 4.2, no GIN for all graphs** (`gin:all-graphs`). For every GIN whose perceptrons have
rectified linear units, whatever their size, and for every number of layers, there are two graphs, with
one feature at all the nodes, that the network maps to the same embedding and that the Weisfeiler–Lehman
test tells apart at the first iteration. They are disjoint unions of complete graphs, of large degrees:
without any bound on the graphs, `gin_power` and `gin_kernel` are false. -/
theorem gin_not_all_graphs (hmlp : ∀ k, IsMLP (mlp k)) (K : ℕ) :
    ∃ (V₁ V₂ : Type) (_ : Fintype V₁) (_ : Fintype V₂) (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂),
      (∀ {𝒳 : Type u} (T : WLTest 𝒳) (b : 𝒳), T.DecidesAt 1 G₁ (fun _ => b) G₂ fun _ => b) ∧
      ginEmbed ε mlp K G₁ (fun _ => a) = ginEmbed ε mlp K G₂ fun _ => a := by
  -- The sum over a complete graph with `s` nodes is a polynomial of `s`, for the large `s`.
  have key : ∀ k : Fin (K + 1), EventuallyPoly (K + 1) fun s => (s : ℝ) • cliqueFeature ε mlp a k s :=
    fun k => by
      have := (eventuallyPoly_cliqueFeature ε mlp a hmlp k).smul 0
      simp only [add_zero] at this
      exact this.mono (Nat.succ_le_succ (Nat.lt_succ_iff.mp k.2))
  choose P hP h using key
  obtain ⟨M, hM⟩ := eventually_atTop.mp (eventually_all.mpr h)
  obtain ⟨l₁, l₂, h₁, h₂, hmem, hsum⟩ := exists_lists_sum_eval_eq (M + 1) (K + 2)
  refine ⟨_, _, inferInstance, inferInstance, cliques l₁, cliques l₂, fun T b hT => ?_, ?_⟩
  · -- A node of the first graph has `M` neighbors, and no node of the second.
    obtain ⟨j, hj⟩ := List.mem_iff_get.mp hmem
    let v : Σ j : Fin l₁.length, Fin (l₁.get j) := ⟨j, ⟨0, by rw [hj]; exact Nat.succ_pos M⟩⟩
    have h3 : T.label (cliques l₁) (fun _ => b) 1 v ∈ nodes (T.label (cliques l₂) (fun _ => b) 1) :=
      hT ▸ mem_nodes.mpr ⟨v, rfl⟩
    obtain ⟨u, hu⟩ := mem_nodes.mp h3
    have h4 := congrArg Multiset.card (Prod.mk.inj (T.hash_injective 0 hu)).2
    simp only [nbhd_eq, Multiset.card_map, card_val] at h4
    have h5 := card_cliques_adj l₁ v
    have h6 := card_cliques_adj l₂ u
    have h7 := h₂ _ (List.get_mem l₂ u.1)
    have h8 : l₁.get v.1 = M + 1 := hj
    omega
  · funext k
    ext i
    rw [ginEmbed_cliques, ginEmbed_cliques]
    have hl : ∀ l : List ℕ, (∀ s ∈ l, M ≤ s) →
        (l.map fun s : ℕ => (s : ℝ) * cliqueFeature ε mlp a k s i).sum =
          (l.map fun s : ℕ => (P k i).eval (s : ℝ)).sum := fun l hl =>
      congrArg List.sum (List.map_congr_left fun s hs => hM s (hl s hs) k i)
    rw [hl l₁ fun s hs => (Nat.le_succ M).trans (h₁ s hs),
      hl l₂ fun s hs => (Nat.le_succ M).trans (h₂ s hs).le]
    refine hsum _ (degree_le_natDegree.trans_lt ?_)
    exact_mod_cast Nat.lt_succ_of_le (hP k i)

end Gin
