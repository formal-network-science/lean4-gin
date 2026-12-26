module

public import Gin.LessPowerful.Max
public import Gin.Preliminaries

/-! # Section 5.2: structures that confuse mean and max-pooling -/

@[expose] public section

namespace Gin

open Finset Matrix

universe u v w

section Colors

variable {H : ℕ → Type u} {C : Type*}

/-- The features of a network on nodes with colors, when the neighborhood of a node of color `a` counts as
the multiset `D a` of colors, and the input feature is `y a`. -/
def colorFeature (N : GNN H) (D : C → Multiset C) (y : C → H 0) : ∀ k, C → H k
  | 0 => y
  | k + 1 => fun a =>
      N.combine k (colorFeature N D y k a) (N.aggregate k ((D a).map (colorFeature N D y k)))

/-- If the aggregation does not distinguish the neighborhood of any node from the multiset `D` of its color,
then the features are functions of the colors. It is the induction of Section 5.2. -/
theorem feature_eq_colorFeature (N : GNN H) {R : Multiset C → Multiset C → Prop}
    (hR : ∀ k (F : C → H k) X Y, R X Y → N.aggregate k (X.map F) = N.aggregate k (Y.map F))
    {D : C → Multiset C} (y : C → H 0) {V : Type v} [Fintype V] {G : SimpleGraph V} {c : V → C}
    (hG : ∀ v, R (nbhd G c v) (D (c v))) (k : ℕ) (v : V) :
    N.feature G (fun v => y (c v)) k v = colorFeature N D y k (c v) := by
  induction k generalizing v with
  | zero => rfl
  | succ k ih =>
    have h1 : nbhd G (N.feature G (fun v => y (c v)) k) v =
        (nbhd G c v).map (colorFeature N D y k) := by
      rw [show N.feature G (fun v => y (c v)) k = colorFeature N D y k ∘ c from funext ih]
      exact (Multiset.map_map _ _ _).symm
    simp only [GNN.feature, colorFeature, ih v, h1, hR k _ _ _ (hG v)]

end Colors

section Pooling

variable {H : ℕ → Type} {m : ℕ → Type} {C : Type*} (f : ∀ k, H k → m k → ℝ)
  (φ : ∀ k, H k → (m k → ℝ) → H (k + 1)) {D : C → Multiset C} (y : C → H 0) {V : Type v} [Fintype V]
  {G : SimpleGraph V} {c : V → C}

theorem meanGNN_feature (hG : ∀ v, SameDistribution (nbhd G c v) (D (c v))) (k : ℕ) (v : V) :
    (meanGNN f φ).feature G (fun v => y (c v)) k v = colorFeature (meanGNN f φ) D y k (c v) :=
  feature_eq_colorFeature _ (R := SameDistribution) (fun k F X Y h => by
    have := meanPool_eq_of_sameDistribution (fun a => f k (F a)) h
    simpa only [meanGNN, meanPool, sumPool, Multiset.map_map, Function.comp_def,
      Multiset.card_map] using this) y hG k v

theorem maxGNN_feature (hG : ∀ v a, a ∈ nbhd G c v ↔ a ∈ D (c v)) (k : ℕ) (v : V) :
    (maxGNN f φ).feature G (fun v => y (c v)) k v = colorFeature (maxGNN f φ) D y k (c v) :=
  feature_eq_colorFeature _ (R := fun X Y => ∀ a, a ∈ X ↔ a ∈ Y) (fun k F X Y h =>
    maxPool_eq_of_mem_iff _ fun z => by simp only [Multiset.mem_map, h]) y hG k v

end Pooling

section Unlabeled

variable {V₁ : Type v} {V₂ : Type w} [Fintype V₁] [Fintype V₂]

/-- The neighborhood of a node that is not isolated, when all the nodes have the same feature. -/
theorem nbhd_unit {V : Type v} [Fintype V] {G : SimpleGraph V} {v : V} (h : ∃ u, G.Adj v u) :
    ∃ d, 1 ≤ d ∧ nbhd G (fun _ => ()) v = d • {()} := by
  refine ⟨(nbhd G (fun _ => ()) v).card, Multiset.card_pos.mpr (nbhd_ne_zero h _), ?_⟩
  rw [Multiset.nsmul_singleton]
  exact Multiset.eq_replicate_card.mpr fun _ _ => rfl

theorem sameDistribution_nsmul_self {𝒳 : Type u} {X : Multiset 𝒳} (hX : X ≠ 0) {d : ℕ}
    (hd : 1 ≤ d) : SameDistribution (d • X) X := by
  have h : d • X ≠ 0 := fun h => hX (Multiset.card_eq_zero.mp (by
    have := congrArg Multiset.card h
    rw [Multiset.card_nsmul, Multiset.card_zero] at this
    exact (Nat.mul_eq_zero.mp this).resolve_left (by omega)))
  rw [sameDistribution_iff_nsmul h hX, Multiset.card_nsmul, ← mul_nsmul', mul_comm]

theorem sameDistribution_nbhd_unit {V : Type v} [Fintype V] {G : SimpleGraph V}
    (h : ∀ v, ∃ u, G.Adj v u) (v : V) : SameDistribution (nbhd G (fun _ => ()) v) {()} := by
  obtain ⟨d, hd, he⟩ := nbhd_unit (h v)
  exact he ▸ sameDistribution_nsmul_self (Multiset.singleton_ne_zero _) hd

theorem mem_nbhd_unit {V : Type v} [Fintype V] {G : SimpleGraph V} (h : ∀ v, ∃ u, G.Adj v u) (v : V)
    (x : Unit) : x ∈ nbhd G (fun _ => ()) v ↔ x ∈ ({()} : Multiset Unit) := by
  obtain ⟨d, hd, he⟩ := nbhd_unit (h v)
  rw [he, Multiset.mem_nsmul_of_ne_zero (by omega)]

/-- **Section 5.2, unlabeled graphs** (`gin:unlabeled`). On graphs without isolated nodes whose nodes all
have the same feature `a`, a network that aggregates by means, or by maxima, gives one feature to all the
nodes of all the graphs. The paper says "any unlabeled graph", and the mean and the maximum over the
neighbors of an isolated node are not defined. -/
theorem mean_max_unlabeled {H : ℕ → Type} {m : ℕ → Type} (f : ∀ k, H k → m k → ℝ)
    (φ : ∀ k, H k → (m k → ℝ) → H (k + 1)) (a : H 0) {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (h₁ : ∀ v, ∃ u, G₁.Adj v u) (h₂ : ∀ v, ∃ u, G₂.Adj v u) (k : ℕ) (v₁ : V₁) (v₂ : V₂) :
    (meanGNN f φ).feature G₁ (fun _ => a) k v₁ = (meanGNN f φ).feature G₂ (fun _ => a) k v₂ ∧
      (maxGNN f φ).feature G₁ (fun _ => a) k v₁ = (maxGNN f φ).feature G₂ (fun _ => a) k v₂ := by
  -- All the nodes have one color, and all the neighborhoods are copies of `{()}`.
  exact ⟨(meanGNN_feature f φ (fun _ => a) (sameDistribution_nbhd_unit h₁) k v₁).trans
      (meanGNN_feature f φ (fun _ => a) (sameDistribution_nbhd_unit h₂) k v₂).symm,
    (maxGNN_feature f φ (fun _ => a) (mem_nbhd_unit h₁) k v₁).trans
      (maxGNN_feature f φ (fun _ => a) (mem_nbhd_unit h₂) k v₂).symm⟩

/-- The networks that aggregate by the elementwise maximum of `f` over the node and its neighbors,
followed by any function: the variants of GIN-0 with max-pooling, in Section 7, when the maximum replaces
the sum over the node and its neighbors. When it replaces the sum over the neighbors only, they are of the
form of `maxGNN`. -/
noncomputable def closedMaxGNN {H : ℕ → Type} {m : ℕ → Type} (f : ∀ k, H k → m k → ℝ)
    (φ : ∀ k, (m k → ℝ) → H (k + 1)) : GNN H where
  A k := Multiset (H k)
  aggregate _ X := X
  combine k h X := φ k (maxPool (f k) (h ::ₘ X))

/-- **Section 5.2, the closed neighborhood** (`gin:closed-unlabeled`). When the mean, or the maximum, is
over the node and its neighbors, as in Equation (2.3), a network gives one feature to all the nodes of all
the unlabeled graphs, isolated nodes included. -/
theorem closed_unlabeled {H : ℕ → Type} {m : ℕ → Type} (f : ∀ k, H k → m k → ℝ)
    (φ : ∀ k, (m k → ℝ) → H (k + 1)) (a : H 0) (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (k : ℕ)
    (v₁ : V₁) (v₂ : V₂) :
    (closedMeanGNN f φ).feature G₁ (fun _ => a) k v₁ =
        (closedMeanGNN f φ).feature G₂ (fun _ => a) k v₂ ∧
      (closedMaxGNN f φ).feature G₁ (fun _ => a) k v₁ =
        (closedMaxGNN f φ).feature G₂ (fun _ => a) k v₂ := by
  -- A network whose layers send `b`, with any number of copies of `b` around, to one feature.
  have key : ∀ N : GNN H, (∀ k (b : H k), ∃ c, ∀ X : Multiset (H k), (∀ x ∈ X, x = b) →
      N.combine k b (N.aggregate k X) = c) → ∀ k, ∃ b, (∀ v, N.feature G₁ (fun _ => a) k v = b) ∧
        ∀ v, N.feature G₂ (fun _ => a) k v = b := fun N hN k => by
    induction k with
    | zero => exact ⟨a, fun _ => rfl, fun _ => rfl⟩
    | succ k ih =>
      obtain ⟨b, h₁, h₂⟩ := ih
      obtain ⟨c, hc⟩ := hN k b
      refine ⟨c, fun v => ?_, fun v => ?_⟩
      · simp only [GNN.feature, h₁ v]
        refine hc _ fun x hx => ?_
        obtain ⟨u, -, rfl⟩ := mem_nbhd.mp hx
        exact h₁ u
      · simp only [GNN.feature, h₂ v]
        refine hc _ fun x hx => ?_
        obtain ⟨u, -, rfl⟩ := mem_nbhd.mp hx
        exact h₂ u
  have hcopies : ∀ (k : ℕ) (b : H k) (X : Multiset (H k)), (∀ x ∈ X, x = b) →
      b ::ₘ X = (X.card + 1) • {b} := fun k b X hX => by
    rw [Multiset.nsmul_singleton, Multiset.replicate_succ, ← Multiset.eq_replicate_card.mpr hX]
  constructor
  · obtain ⟨b, h₁, h₂⟩ := key (closedMeanGNN f φ) (fun k b => ⟨φ k (meanPool (f k) {b}), fun X hX => by
      change φ k (meanPool (f k) (b ::ₘ X)) = _
      rw [hcopies k b X hX, meanPool_nsmul _ (Nat.succ_le_succ (Nat.zero_le _))]⟩) k
    rw [h₁, h₂]
  · obtain ⟨b, h₁, h₂⟩ := key (closedMaxGNN f φ) (fun k b => ⟨φ k (maxPool (f k) {b}), fun X hX => by
      change φ k (maxPool (f k) (b ::ₘ X)) = _
      rw [hcopies k b X hX, maxPool_eq_of_mem_iff (f k) fun x =>
        Multiset.mem_nsmul_of_ne_zero (Nat.succ_ne_zero X.card)]⟩) k
    rw [h₁, h₂]

/-- **Section 7, mean aggregation with the mean as readout** (`gin:mean-readout`). On unlabeled graphs, a
network that aggregates by means and whose readout is a mean too gives the same embedding to all the
graphs, whatever their sizes. In the paper's words, such networks "fail to capture any structures of the
unlabeled graphs". The readout here is over the layer `K`, and `K` is any number, so that the readouts of
all the layers, in Equation (4.2), are the same too. The mean over the neighbors needs graphs without
isolated nodes, and the mean over the closed neighborhood does not. -/
theorem mean_readout_unlabeled {H : ℕ → Type} {m : ℕ → Type} {ι : Type*} [Nonempty V₁] [Nonempty V₂]
    (f : ∀ k, H k → m k → ℝ) (φ : ∀ k, H k → (m k → ℝ) → H (k + 1)) (ψ : ∀ k, (m k → ℝ) → H (k + 1))
    (a : H 0) (K : ℕ) (r : H K → ι → ℝ) (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) :
    ((∀ v, ∃ u, G₁.Adj v u) → (∀ v, ∃ u, G₂.Adj v u) →
      (meanGNN f φ).embed (meanPool r) G₁ (fun _ => a) =
        (meanGNN f φ).embed (meanPool r) G₂ fun _ => a) ∧
      (closedMeanGNN f ψ).embed (meanPool r) G₁ (fun _ => a) =
        (closedMeanGNN f ψ).embed (meanPool r) G₂ fun _ => a := by
  -- The mean of copies of one vector does not depend on their number.
  have key : ∀ N : GNN H, (∀ v₁ v₂, N.feature G₁ (fun _ => a) K v₁ = N.feature G₂ (fun _ => a) K v₂) →
      N.embed (meanPool r) G₁ (fun _ => a) = N.embed (meanPool r) G₂ fun _ => a := fun N h => by
    obtain ⟨v₀⟩ := ‹Nonempty V₂›
    obtain ⟨u₀⟩ := ‹Nonempty V₁›
    have hc : ∀ {V : Type _} [Fintype V] (g : V → H K) (b : H K), (∀ v, g v = b) →
        nodes g = (Fintype.card V) • {b} := fun g b hg => by
      rw [Multiset.nsmul_singleton, ← card_nodes g]
      exact Multiset.eq_replicate_card.mpr fun x hx => by
        obtain ⟨v, rfl⟩ := mem_nodes.mp hx
        exact hg v
    have h₁ := hc _ (N.feature G₂ (fun _ => a) K v₀) fun v => h v v₀
    have h₂ : nodes (N.feature G₂ (fun _ => a) K) =
        (Fintype.card V₂) • {N.feature G₂ (fun _ => a) K v₀} := by
      rw [Multiset.nsmul_singleton, ← card_nodes (N.feature G₂ (fun _ => a) K)]
      exact Multiset.eq_replicate_card.mpr fun x hx => by
        obtain ⟨v, rfl⟩ := mem_nodes.mp hx
        exact (h u₀ v).symm.trans (h u₀ v₀)
    rw [GNN.embed, GNN.embed, h₁, h₂, meanPool_nsmul r Fintype.card_pos,
      meanPool_nsmul r Fintype.card_pos]
  exact ⟨fun h₁ h₂ => key _ fun v₁ v₂ => (mean_max_unlabeled f φ a h₁ h₂ K v₁ v₂).1,
    key _ fun v₁ v₂ => (closed_unlabeled f ψ a G₁ G₂ K v₁ v₂).1⟩

end Unlabeled

section Figure

variable {H : ℕ → Type} {m : ℕ → Type} (f : ∀ k, H k → m k → ℝ)
  (φ : ∀ k, H k → (m k → ℝ) → H (k + 1))

/-- **Figure 3a** (`fig:all-same`). All the nodes have the feature `a`. Mean and max-pooling give the
centers with two and with three neighbors the same feature after any number of layers. The sums over their
neighborhoods are `2 f(a)` and `3 f(a)`, which differ when `f(a)` is not zero. -/
theorem figure3a (a : H 0) (k : ℕ) :
    (meanGNN f φ).feature (star 2) (fun _ => a) k 0 = (meanGNN f φ).feature (star 3) (fun _ => a) k 0 ∧
    (maxGNN f φ).feature (star 2) (fun _ => a) k 0 = (maxGNN f φ).feature (star 3) (fun _ => a) k 0 ∧
    sumPool (f 0) (nbhd (star 2) (fun _ => a) 0) = 2 • f 0 a ∧
    sumPool (f 0) (nbhd (star 3) (fun _ => a) 0) = 3 • f 0 a ∧ (f 0 a ≠ 0 → 2 • f 0 a ≠ 3 • f 0 a) := by
  have h2 : nbhd (star 2) (fun _ => a) 0 = 2 • {a} := by
    rw [nbhd_eq, show ({u | (star 2).Adj 0 u} : Finset _) = {1, 2} by decide]
    rfl
  have h3 : nbhd (star 3) (fun _ => a) 0 = 3 • {a} := by
    rw [nbhd_eq, show ({u | (star 3).Adj 0 u} : Finset _) = {1, 2, 3} by decide]
    rfl
  obtain ⟨h4, h5⟩ := mean_max_unlabeled f φ a (G₁ := star 2) (G₂ := star 3) (by decide) (by decide)
    k 0 0
  refine ⟨h4, h5, ?_, ?_, fun hne h => hne ?_⟩
  · rw [h2, sumPool_nsmul]; simp [sumPool]
  · rw [h3, sumPool_nsmul]; simp [sumPool]
  · rw [succ_nsmul _ 2] at h
    exact left_eq_add.mp h

/-- The colors of the nodes of Figures 3b and 3c. -/
inductive Color
  | blue | green | red
  deriving DecidableEq, Fintype

open Color

/-- The neighborhoods in Figures 3b and 3c: a green and a red node around a blue one, and a blue node next
to the others. -/
def neighborColors : Color → Multiset Color
  | blue => {green, red}
  | green => {blue}
  | red => {blue}

/-- **Figure 3b** (`fig:max-fail`). The blue center has a green and a red neighbor in one graph, and a
green and two red ones in the other. Max-pooling gives the two centers the same feature after any number
of layers. The means of `h_g` and `h_r` over the two neighborhoods are different when `h_g ≠ h_r`, and the
sums are when `h_r ≠ 0`. The paper says that the sum still works, and gives the difference of the means as
the reason. -/
theorem figure3b (y : Color → H 0) (k : ℕ) :
    (maxGNN f φ).feature (star 2) (fun v => y (![blue, green, red] v)) k 0 =
      (maxGNN f φ).feature (star 3) (fun v => y (![blue, green, red, red] v)) k 0 ∧
    ∀ {ι : Type} (h : Color → ι → ℝ),
      (h green ≠ h red → meanPool h (nbhd (star 2) ![blue, green, red] 0) ≠
        meanPool h (nbhd (star 3) ![blue, green, red, red] 0)) ∧
      (h red ≠ 0 → sumPool h (nbhd (star 2) ![blue, green, red] 0) ≠
        sumPool h (nbhd (star 3) ![blue, green, red, red] 0)) := by
  have h2 : nbhd (star 2) ![blue, green, red] 0 = {green, red} := by rw [nbhd_eq]; decide
  have h3 : nbhd (star 3) ![blue, green, red, red] 0 = {green, red, red} := by rw [nbhd_eq]; decide
  have e2 : ∀ v a, a ∈ nbhd (star 2) ![blue, green, red] v ↔
      a ∈ neighborColors (![blue, green, red] v) := by
    simp only [nbhd_eq]
    decide
  have e3 : ∀ v a, a ∈ nbhd (star 3) ![blue, green, red, red] v ↔
      a ∈ neighborColors (![blue, green, red, red] v) := by
    simp only [nbhd_eq]
    decide
  refine ⟨(maxGNN_feature f φ y e2 k 0).trans (maxGNN_feature f φ y e3 k 0).symm,
    fun h => ⟨fun hne he => ?_, fun hne he => ?_⟩⟩
  · rw [h2, h3] at he
    refine hne (funext fun i => ?_)
    have := congrFun he i
    simp only [meanPool_apply, sumPool_apply, Multiset.insert_eq_cons, Multiset.map_cons,
      Multiset.map_singleton, Multiset.sum_cons, Multiset.sum_singleton, Multiset.card_cons,
      Multiset.card_singleton] at this
    push_cast at this
    linarith
  · rw [h2, h3] at he
    refine hne (funext fun i => ?_)
    have := congrFun he i
    simp only [sumPool_apply, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
      Multiset.sum_cons, Multiset.sum_singleton] at this
    simp only [Pi.zero_apply]
    linarith

/-- **Figure 3c** (`fig:mean-fail`). The blue center has a green and a red neighbor in one graph, and two of
each in the other. Mean and max-pooling both give the two centers the same feature after any number of
layers. -/
theorem figure3c (y : Color → H 0) (k : ℕ) :
    (meanGNN f φ).feature (star 2) (fun v => y (![blue, green, red] v)) k 0 =
      (meanGNN f φ).feature (star 4) (fun v => y (![blue, green, green, red, red] v)) k 0 ∧
    (maxGNN f φ).feature (star 2) (fun v => y (![blue, green, red] v)) k 0 =
      (maxGNN f φ).feature (star 4) (fun v => y (![blue, green, green, red, red] v)) k 0 := by
  have e2 : ∀ v, SameDistribution (nbhd (star 2) ![blue, green, red] v)
      (neighborColors (![blue, green, red] v)) := fun v => by
    rw [nbhd_eq, sameDistribution_iff_nsmul (by decide +revert) (by decide +revert)]
    decide +revert
  have e4 : ∀ v, SameDistribution (nbhd (star 4) ![blue, green, green, red, red] v)
      (neighborColors (![blue, green, green, red, red] v)) := fun v => by
    rw [nbhd_eq, sameDistribution_iff_nsmul (by decide +revert) (by decide +revert)]
    decide +revert
  have e2' : ∀ v a, a ∈ nbhd (star 2) ![blue, green, red] v ↔
      a ∈ neighborColors (![blue, green, red] v) := by
    simp only [nbhd_eq]
    decide
  have e4' : ∀ v a, a ∈ nbhd (star 4) ![blue, green, green, red, red] v ↔
      a ∈ neighborColors (![blue, green, green, red, red] v) := by
    simp only [nbhd_eq]
    decide
  exact ⟨(meanGNN_feature f φ y e2 k 0).trans (meanGNN_feature f φ y e4 k 0).symm,
    (maxGNN_feature f φ y e2' k 0).trans (maxGNN_feature f φ y e4' k 0).symm⟩

end Figure

section LessPowerful

/-- The cycle with four nodes. -/
def square : SimpleGraph (Fin 4) where
  Adj u v := v = u + 1 ∨ u = v + 1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by decide⟩

instance : DecidableRel square.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

/-- **Section 5, less powerful than the test** (`gin:less-powerful`). The Weisfeiler–Lehman test tells
apart two graphs that no network aggregating by means or by maxima tells apart, whatever its readout: the
complete graph and the cycle with four nodes, without labels. The mean is over the neighbors, followed by
any function of the node and the mean, or over the node and its neighbors, as in the graph convolutional
network of Equation (2.3). -/
theorem mean_max_less_powerful : ∃ (V : Type) (_ : Fintype V) (G₁ G₂ : SimpleGraph V),
    (∀ {𝒳 : Type u} (T : WLTest 𝒳) (a : 𝒳), ∃ k, T.DecidesAt k G₁ (fun _ => a) G₂ (fun _ => a)) ∧
    ∀ {H : ℕ → Type} {m : ℕ → Type} (f : ∀ k, H k → m k → ℝ)
      (φ : ∀ k, H k → (m k → ℝ) → H (k + 1)) (a : H 0) (K : ℕ),
      nodes ((meanGNN f φ).feature G₁ (fun _ => a) K) =
        nodes ((meanGNN f φ).feature G₂ (fun _ => a) K) ∧
      nodes ((maxGNN f φ).feature G₁ (fun _ => a) K) =
        nodes ((maxGNN f φ).feature G₂ (fun _ => a) K) ∧
      ∀ ψ : ∀ k, (m k → ℝ) → H (k + 1),
        nodes ((closedMeanGNN f ψ).feature G₁ (fun _ => a) K) =
          nodes ((closedMeanGNN f ψ).feature G₂ (fun _ => a) K) := by
  refine ⟨Fin 4, inferInstance, ⊤, square, fun {𝒳} T a => ⟨1, fun h => ?_⟩, fun f φ a K => ?_⟩
  · -- After one iteration, the label of a node has the number of its neighbors.
    have h1 : T.label ⊤ (fun _ : Fin 4 => a) 1 0 ∈ nodes (T.label square (fun _ => a) 1) :=
      h ▸ mem_nodes.mpr ⟨0, rfl⟩
    obtain ⟨u, hu⟩ := mem_nodes.mp h1
    have h2 := congrArg Multiset.card (Prod.mk.inj (T.hash_injective 0 hu)).2
    simp only [nbhd_eq, Multiset.card_map, card_val] at h2
    have h3 : ∀ u : Fin 4, #{w | square.Adj u w} ≠ #{w | (⊤ : SimpleGraph (Fin 4)).Adj 0 w} := by
      decide
    exact h3 u h2
  · have key := mean_max_unlabeled f φ a (G₁ := (⊤ : SimpleGraph (Fin 4))) (G₂ := square)
      (by decide) (by decide) K
    exact ⟨congrArg nodes (funext fun v => (key v v).1), congrArg nodes (funext fun v => (key v v).2),
      fun ψ => congrArg nodes (funext fun v => (closed_unlabeled f ψ a _ _ K v v).1)⟩

end LessPowerful

section Variants

variable {V₁ : Type v} {V₂ : Type w} [Fintype V₁] [Fintype V₂]

/-- **Section 5.2, GraphSAGE** (`gin:graphsage`). The pooling variant of GraphSAGE gives one feature to all
the nodes of all the unlabeled graphs without isolated nodes. -/
theorem graphSage_unlabeled {d p : ℕ → ℕ} (W : ∀ k, Matrix (Fin (p k)) (Fin (d k)) ℝ)
    (φ : ∀ k, (Fin (d k) → ℝ) → (Fin (p k) → ℝ) → Fin (d (k + 1)) → ℝ) (a : Fin (d 0) → ℝ)
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (h₁ : ∀ v, ∃ u, G₁.Adj v u)
    (h₂ : ∀ v, ∃ u, G₂.Adj v u) (k : ℕ) (v₁ : V₁) (v₂ : V₂) :
    (graphSage W φ).feature G₁ (fun _ => a) k v₁ = (graphSage W φ).feature G₂ (fun _ => a) k v₂ :=
  (mean_max_unlabeled (fun k h => relu (W k *ᵥ h)) φ a h₁ h₂ k v₁ v₂).2

/-- **Section 5.2, graph convolutional networks** (`gin:gcn-unlabeled`). Equation (2.3), with the mean over
the closed neighborhood, gives one feature to all the nodes of all the unlabeled graphs. -/
theorem gcnFeature_unlabeled {d : ℕ → ℕ} (W : ∀ k, Matrix (Fin (d (k + 1))) (Fin (d k)) ℝ)
    (a : Fin (d 0) → ℝ) (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (k : ℕ) (v₁ : V₁) (v₂ : V₂) :
    gcnFeature W G₁ (fun _ => a) k v₁ = gcnFeature W G₂ (fun _ => a) k v₂ := by
  rw [gcnFeature_eq_feature, gcnFeature_eq_feature]
  exact (closed_unlabeled (H := fun k => Fin (d k) → ℝ) (m := fun k => Fin (d k)) (fun _ => id)
    (fun k h => relu (W k *ᵥ h)) a G₁ G₂ k v₁ v₂).1

/-- **Section 5.2, Figure 3c and Equation (2.3)** (`gin:gcn-figure3c`). The figure is about networks that
"aggregate neighbors first before combining them with the central node". Equation (2.3) takes the mean
over the node and its neighbors at once, and it can tell the two centers apart: with the features `0` for
blue and `1` for green and red, the means are `2/3` and `4/5`. -/
theorem gcnFeature_figure3c : ∃ (W : ∀ _ : ℕ, Matrix (Fin 1) (Fin 1) ℝ) (y : Color → Fin 1 → ℝ),
    gcnFeature (d := fun _ => 1) W (star 2) (fun v => y (![.blue, .green, .red] v)) 1 0 ≠
      gcnFeature (d := fun _ => 1) W (star 4)
        (fun v => y (![.blue, .green, .green, .red, .red] v)) 1 0 := by
  let y : Color → Fin 1 → ℝ := fun c _ => if c = .blue then 0 else 1
  refine ⟨fun _ => 1, y, fun h => ?_⟩
  have h2 : nbhd (star 2) (fun v => y (![.blue, .green, .red] v)) 0 = {y .green, y .red} := by
    rw [nbhd_eq, show ({u | (star 2).Adj 0 u} : Finset _) = {1, 2} by decide]
    rfl
  have h4 : nbhd (star 4) (fun v => y (![.blue, .green, .green, .red, .red] v)) 0 =
      {y .green, y .green, y .red, y .red} := by
    rw [nbhd_eq, show ({u | (star 4).Adj 0 u} : Finset _) = {1, 2, 3, 4} by decide]
    rfl
  have h5 := congrFun h 0
  simp only [gcnFeature, h2, h4, one_mulVec, relu, meanPool_apply, sumPool_apply] at h5
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.sum_cons,
    Multiset.sum_singleton, Multiset.card_cons, Multiset.card_singleton, id, y] at h5
  norm_num at h5

end Variants

end Gin
