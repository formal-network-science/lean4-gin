module

public import Gin.Powerful.Upper
public import Mathlib.Basic.Countable.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite

/-! # Section 4: networks as powerful as the Weisfeiler–Lehman test -/

@[expose] public section

namespace Gin

open Finset

universe u v w

section Condition

variable {V₁ : Type v} {V₂ : Type w} [Fintype V₁] [Fintype V₂] {H : ℕ → Type u}
  {G₁ : SimpleGraph V₁} {x₁ : V₁ → H 0} {G₂ : SimpleGraph V₂} {x₂ : V₂ → H 0}

/-- The induction of the proof of Theorem 3: there is an injective function `φ` with
`h_v^(k) = φ (l_v^(k))`, that is, two nodes have the same feature if and only if they have the same label.
-/
theorem feature_eq_iff_label_eq (T : WLTest (H 0)) {N : GNN H}
    (hf : ∀ k, Function.Injective (N.aggregate k))
    (hφ : ∀ k, Function.Injective fun p : H k × N.A k => N.combine k p.1 p.2) (k : ℕ) (v₁ : V₁)
    (v₂ : V₂) :
    N.feature G₁ x₁ k v₁ = N.feature G₂ x₂ k v₂ ↔ T.label G₁ x₁ k v₁ = T.label G₂ x₂ k v₂ := by
  induction k generalizing v₁ v₂ with
  | zero => exact T.init_injective.eq_iff.symm
  | succ k ih =>
    have h1 : nbhd G₁ (T.label G₁ x₁ k) v₁ = nbhd G₂ (T.label G₂ x₂ k) v₂ ↔
        nbhd G₁ (N.feature G₁ x₁ k) v₁ = nbhd G₂ (N.feature G₂ x₂ k) v₂ :=
      ⟨nbhd_eq_nbhd fun u u' => (ih u u').mpr, nbhd_eq_nbhd fun u u' => (ih u u').mp⟩
    rw [T.label_succ_eq_iff, ← ih, h1]
    exact ((hφ k).eq_iff (a := (_, _)) (b := (_, _))).trans
      (Prod.mk_inj.trans (and_congr_right' (hf k).eq_iff))

/-- **Theorem 3** (`theorem:condition`). Let the functions `f` that aggregate the features of the neighbors
and the functions `φ` that combine the result with the feature of the node be injective, and the readout
too. If the Weisfeiler–Lehman test decides that two graphs are not isomorphic at the iteration `k`, then the
network with any number `K ≥ k` of layers maps them to different embeddings. -/
theorem theorem3 (T : WLTest (H 0)) (N : GNN H) (hf : ∀ k, Function.Injective (N.aggregate k))
    (hφ : ∀ k, Function.Injective fun p : H k × N.A k => N.combine k p.1 p.2) {k K : ℕ}
    (hK : k ≤ K) {β : Type*} (readout : Multiset (H K) → β) (hr : Function.Injective readout)
    (h : T.DecidesAt k G₁ x₁ G₂ x₂) : N.embed readout G₁ x₁ ≠ N.embed readout G₂ x₂ :=
  fun he => h.mono hK (nodes_eq_nodes (fun v₁ v₂ => (feature_eq_iff_label_eq T hf hφ K v₁ v₂).mp) (hr he))

/-- **Section 3, a maximally powerful network** (`gin:maximal`). A network with injective functions maps two
nodes to the same feature only if they have the same rooted subtree structure, with the same features on the
corresponding nodes. -/
theorem feature_eq_iff_subtree_eq {N : GNN H} (hf : ∀ k, Function.Injective (N.aggregate k))
    (hφ : ∀ k, Function.Injective fun p : H k × N.A k => N.combine k p.1 p.2) (k : ℕ) (v₁ : V₁)
    (v₂ : V₂) :
    N.feature G₁ x₁ k v₁ = N.feature G₂ x₂ k v₂ ↔ subtree G₁ x₁ k v₁ = subtree G₂ x₂ k v₂ :=
  (feature_eq_iff_label_eq (WLTest.canonical (H 0)) hf hφ k v₁ v₂).trans
    (label_eq_iff_subtree_eq (WLTest.canonical (H 0)) k v₁ v₂)

end Condition

section Necessity

variable {H : ℕ → Type u}

/-- **Section 3, the layers must be injective** (`gin:injective-layers`). A network maps two nodes to the
same feature only if they have the same rooted subtree structure, for every number of layers, if and only
if each of its layers is injective on the pairs of a feature and a multiset of features that occur at the
nodes of graphs. -/
theorem maximal_iff_injective (N : GNN H) :
    (∀ (k : ℕ) {V₁ V₂ : Type v} [Fintype V₁] [Fintype V₂] (G₁ : SimpleGraph V₁) (x₁ : V₁ → H 0)
      (G₂ : SimpleGraph V₂) (x₂ : V₂ → H 0) (v₁ : V₁) (v₂ : V₂),
      N.feature G₁ x₁ k v₁ = N.feature G₂ x₂ k v₂ → subtree G₁ x₁ k v₁ = subtree G₂ x₂ k v₂) ↔
    ∀ (k : ℕ) {V₁ V₂ : Type v} [Fintype V₁] [Fintype V₂] (G₁ : SimpleGraph V₁) (x₁ : V₁ → H 0)
      (G₂ : SimpleGraph V₂) (x₂ : V₂ → H 0) (v₁ : V₁) (v₂ : V₂),
      N.feature G₁ x₁ (k + 1) v₁ = N.feature G₂ x₂ (k + 1) v₂ →
        N.feature G₁ x₁ k v₁ = N.feature G₂ x₂ k v₂ ∧
          nbhd G₁ (N.feature G₁ x₁ k) v₁ = nbhd G₂ (N.feature G₂ x₂ k) v₂ := by
  refine ⟨fun h k V₁ V₂ _ _ G₁ x₁ G₂ x₂ v₁ v₂ he => ?_, fun h k => ?_⟩
  · -- The features are functions of the subtrees.
    have hfac : ∀ (u₁ : V₁) (u₂ : V₂), subtree G₁ x₁ k u₁ = subtree G₂ x₂ k u₂ →
        N.feature G₁ x₁ k u₁ = N.feature G₂ x₂ k u₂ := fun u₁ u₂ hu =>
      feature_eq_of_label_eq (WLTest.canonical (H 0)) N k u₁ u₂
        ((label_eq_iff_subtree_eq (WLTest.canonical (H 0)) k u₁ u₂).mpr hu)
    obtain ⟨h1, h2⟩ := subtree_succ_eq_iff.mp (h (k + 1) G₁ x₁ G₂ x₂ v₁ v₂ he)
    refine ⟨hfac v₁ v₂ ?_, nbhd_eq_nbhd hfac h2⟩
    exact subtree_eq_of_succ k v₁ v₂ (subtree_succ_eq_iff.mpr ⟨h1, h2⟩)
  · intro V₁ V₂ _ _ G₁ x₁ G₂ x₂
    have key : ∀ k v₁ v₂, N.feature G₁ x₁ k v₁ = N.feature G₂ x₂ k v₂ →
        x₁ v₁ = x₂ v₂ ∧ subtree G₁ x₁ k v₁ = subtree G₂ x₂ k v₂ := fun k => by
      induction k with
      | zero => exact fun v₁ v₂ he => ⟨he, he⟩
      | succ k ih =>
        intro v₁ v₂ he
        obtain ⟨h1, h2⟩ := h k G₁ x₁ G₂ x₂ v₁ v₂ he
        have h3 := (ih v₁ v₂ h1).1
        exact ⟨h3, subtree_succ_eq_iff.mpr ⟨h3, nbhd_eq_nbhd (fun u₁ u₂ hu => (ih u₁ u₂ hu).2) h2⟩⟩
    exact fun v₁ v₂ he => (key k v₁ v₂ he).2

/-- **Section 3, the aggregation must be injective** (`gin:must-be-injective`). If the first layer of a
network maps two nodes to the same feature only if they have the same rooted subtree structure of height
`1`, then its aggregation is injective on multisets, and the layer is injective on the pairs of a feature
and a multiset. -/
theorem injective_of_maximal (N : GNN H)
    (h : ∀ {V₁ V₂ : Type} [Fintype V₁] [Fintype V₂] (G₁ : SimpleGraph V₁) (x₁ : V₁ → H 0)
      (G₂ : SimpleGraph V₂) (x₂ : V₂ → H 0) (v₁ : V₁) (v₂ : V₂),
      N.feature G₁ x₁ 1 v₁ = N.feature G₂ x₂ 1 v₂ → subtree G₁ x₁ 1 v₁ = subtree G₂ x₂ 1 v₂) :
    Function.Injective (N.aggregate 0) ∧
      Function.Injective fun p : H 0 × Multiset (H 0) => N.combine 0 p.1 (N.aggregate 0 p.2) := by
  have h1 : Function.Injective fun p : H 0 × Multiset (H 0) =>
      N.combine 0 p.1 (N.aggregate 0 p.2) := by
    rintro ⟨c, X⟩ ⟨c', X'⟩ he
    -- The multisets are the neighborhoods of the centers of two stars.
    obtain ⟨n, x, rfl, rfl⟩ := exists_nbhd_star c X
    obtain ⟨n', x', rfl, rfl⟩ := exists_nbhd_star c' X'
    obtain ⟨h2, h3⟩ := subtree_succ_eq_iff.mp (h (star n) x (star n') x' 0 0 he)
    exact Prod.ext h2 h3
  refine ⟨fun X Y hXY => ?_, h1⟩
  have key : ∀ c, X = Y := fun c =>
    congrArg Prod.snd (h1 (show N.combine 0 c (N.aggregate 0 X) = N.combine 0 c (N.aggregate 0 Y) by
      rw [hXY]) : (c, X) = (c, Y))
  rcases X.empty_or_exists_mem with rfl | ⟨c, -⟩
  · rcases Y.empty_or_exists_mem with rfl | ⟨c, -⟩
    · rfl
    · exact key c
  · exact key c

end Necessity

section Instance

/-- The network whose aggregation keeps the multiset of the features of the neighbors, and whose
combination is the pair. -/
def injectiveGNN (𝒳 : Type u) : GNN (WLTest.canonicalLabel 𝒳) where
  A k := Multiset (WLTest.canonicalLabel 𝒳 k)
  aggregate _ := id
  combine _ := Prod.mk

theorem injectiveGNN_aggregate (𝒳 : Type u) (k : ℕ) :
    Function.Injective ((injectiveGNN 𝒳).aggregate k) := Function.injective_id

theorem injectiveGNN_combine (𝒳 : Type u) (k : ℕ) :
    Function.Injective fun p : WLTest.canonicalLabel 𝒳 k × (injectiveGNN 𝒳).A k =>
      (injectiveGNN 𝒳).combine k p.1 p.2 := Function.injective_id

instance countable_canonicalLabel (𝒳 : Type u) [Countable 𝒳] :
    ∀ k, Countable (WLTest.canonicalLabel 𝒳 k)
  | 0 => ‹Countable 𝒳›
  | k + 1 => by
    have := countable_canonicalLabel 𝒳 k
    have : Countable (Multiset (WLTest.canonicalLabel 𝒳 k)) := Quotient.countable
    exact inferInstanceAs (Countable (WLTest.canonicalLabel 𝒳 k × Multiset _))

/-- The conditions of Theorem 3 can be met when the space of the input features is countable, with
embeddings in `ℝ^n` for any `n ≥ 1`. -/
theorem exists_injective_readout (𝒳 : Type u) [Countable 𝒳] (K : ℕ) {n : ℕ} (hn : 0 < n) :
    ∃ readout : Multiset (WLTest.canonicalLabel 𝒳 K) → Fin n → ℝ,
      Function.Injective readout := by
  have : Countable (Multiset (WLTest.canonicalLabel 𝒳 K)) := Quotient.countable
  obtain ⟨g, hg⟩ := exists_injective_nat (Multiset (WLTest.canonicalLabel 𝒳 K))
  exact ⟨fun X _ => g X, fun X Y h => hg (Nat.cast_injective (congrFun h ⟨0, hn⟩))⟩

end Instance

section Regular

variable {V₁ : Type v} {V₂ : Type w} [Fintype V₁] [Fintype V₂] {𝒳 : Type u}

theorem nbhd_of_regular {V : Type v} [Fintype V] {α : Type*} {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : ℕ} (hG : G.IsRegularOfDegree d) {h : V → α} {l : α}
    (hl : ∀ v, h v = l) (v : V) : nbhd G h v = Multiset.replicate d l := by
  classical
  obtain rfl : h = fun _ => l := funext hl
  rw [nbhd_eq, Multiset.map_const', ← hG v, ← G.card_neighborFinset_eq_degree v,
    G.neighborFinset_eq_filter]
  rfl

/-- **Section 4, regular graphs** (`gin:regular`). The Weisfeiler–Lehman test does not distinguish two
regular graphs with the same number of nodes and the same degree, when all the nodes have the same
feature. -/
theorem not_decidesAt_of_regular (T : WLTest 𝒳) (a : 𝒳) {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] {d : ℕ}
    (h₁ : G₁.IsRegularOfDegree d) (h₂ : G₂.IsRegularOfDegree d)
    (hV : Fintype.card V₁ = Fintype.card V₂) (k : ℕ) :
    ¬ T.DecidesAt k G₁ (fun _ => a) G₂ (fun _ => a) := by
  classical
  have key : ∀ k, ∃ l, (∀ v, T.label G₁ (fun _ => a) k v = l) ∧
      ∀ v, T.label G₂ (fun _ => a) k v = l := fun k => by
    induction k with
    | zero => exact ⟨T.init a, fun _ => rfl, fun _ => rfl⟩
    | succ k ih =>
      obtain ⟨l, hl₁, hl₂⟩ := ih
      refine ⟨T.hash k (l, Multiset.replicate d l), fun v => ?_, fun v => ?_⟩
      · simp only [WLTest.label, nbhd_of_regular h₁ hl₁, hl₁]
      · simp only [WLTest.label, nbhd_of_regular h₂ hl₂, hl₂]
  obtain ⟨l, hl₁, hl₂⟩ := key k
  refine not_not_intro ?_
  rw [show T.label G₁ (fun _ => a) k = fun _ => l from funext hl₁,
    show T.label G₂ (fun _ => a) k = fun _ => l from funext hl₂]
  simp [nodes, hV]

/-- The cycle with six nodes. -/
def hexagon : SimpleGraph (Fin 6) := SimpleGraph.fromRel fun i j => j = i + 1

/-- Two disjoint triangles. -/
def twoTriangles : SimpleGraph (Fin 6) := SimpleGraph.fromRel fun i j => i.val / 3 = j.val / 3

instance : DecidableRel hexagon.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))
instance : DecidableRel twoTriangles.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))

/-- **Section 4, an exception** (`gin:exception`). Two graphs that are not isomorphic and that the
Weisfeiler–Lehman test does not distinguish: the cycle with six nodes and two disjoint triangles. -/
theorem hexagon_twoTriangles (T : WLTest 𝒳) (a : 𝒳) :
    ¬ Isomorphic hexagon (fun _ => a) twoTriangles (fun _ => a) ∧
      ∀ k, ¬ T.DecidesAt k hexagon (fun _ => a) twoTriangles (fun _ => a) := by
  refine ⟨?_, fun k => not_decidesAt_of_regular T a (d := 2)
    (by intro v; revert v; decide) (by intro v; revert v; decide) rfl k⟩
  rintro ⟨e, -⟩
  have h : ∀ i j k, ¬ (hexagon.Adj i j ∧ hexagon.Adj j k ∧ hexagon.Adj i k) := by decide
  refine h (e.symm 0) (e.symm 1) (e.symm 2) ⟨?_, ?_, ?_⟩ <;>
    exact e.symm.map_adj_iff.mpr (by decide)

/-- **Section 4, isomorphic graphs** (`gin:isomorphic`). Every graph neural network maps isomorphic graphs
to the same embedding, so that a network which maps every two non-isomorphic graphs to different
embeddings decides graph isomorphism. -/
theorem embed_eq_of_isomorphic {H : ℕ → Type u} (N : GNN H) {K : ℕ} {β : Type*}
    (readout : Multiset (H K) → β) {G₁ : SimpleGraph V₁} {x₁ : V₁ → H 0} {G₂ : SimpleGraph V₂}
    {x₂ : V₂ → H 0} (h : Isomorphic G₁ x₁ G₂ x₂) : N.embed readout G₁ x₁ = N.embed readout G₂ x₂ :=
  by_contra fun hne =>
    (WLTest.canonical (H 0)).not_decidesAt_of_isomorphic h K (lemma2 _ N readout hne)

/-- **Section 4, no network decides graph isomorphism** (`gin:not-complete`). Every graph neural network,
with any readout, maps two graphs that are not isomorphic to the same embedding: the cycle with six nodes
and two disjoint triangles, with one feature at all the nodes. -/
theorem embed_hexagon_eq {H : ℕ → Type u} (N : GNN H) {K : ℕ} {β : Type*}
    (readout : Multiset (H K) → β) (a : H 0) :
    ¬ Isomorphic hexagon (fun _ => a) twoTriangles (fun _ => a) ∧
      N.embed readout hexagon (fun _ => a) = N.embed readout twoTriangles (fun _ => a) :=
  have h := hexagon_twoTriangles (WLTest.canonical (H 0)) a
  ⟨h.1, by_contra fun hne => h.2 K (lemma2 _ N readout hne)⟩

end Regular

section Iterations

variable {V₁ : Type v} {V₂ : Type w} [Fintype V₁] [Fintype V₂] {𝒳 : Type u}

/-- **Section 4, the number of iterations** (`gin:iterations`). The Weisfeiler–Lehman test makes its
decision within `|V₁| + |V₂|` iterations. In Theorem 3 the paper asks for "a sufficient number of GNN
layers", without a number.
An iteration that splits no class of nodes with the same label is followed by no other split, and there
are at most as many classes as nodes. -/
theorem exists_decidesAt_le (T : WLTest 𝒳) (G₁ : SimpleGraph V₁) (x₁ : V₁ → 𝒳)
    (G₂ : SimpleGraph V₂) (x₂ : V₂ → 𝒳) (h : ∃ k, T.DecidesAt k G₁ x₁ G₂ x₂) :
    ∃ k ≤ Fintype.card V₁ + Fintype.card V₂, T.DecidesAt k G₁ x₁ G₂ x₂ := by
  classical
  -- The labels of the nodes of both graphs.
  let L : ∀ k, V₁ ⊕ V₂ → T.Label k := fun k => Sum.elim (T.label G₁ x₁ k) (T.label G₂ x₂ k)
  let N : ∀ k, V₁ ⊕ V₂ → Multiset (T.Label k) := fun k =>
    Sum.elim (nbhd G₁ (T.label G₁ x₁ k)) (nbhd G₂ (T.label G₂ x₂ k))
  have hL : ∀ k a, L (k + 1) a = T.hash k (L k a, N k a) := fun k a => by
    rcases a with a | a <;> rfl
  have hiff : ∀ k a b, L (k + 1) a = L (k + 1) b ↔ L k a = L k b ∧ N k a = N k b := fun k a b => by
    rw [hL, hL, (T.hash_injective k).eq_iff, Prod.mk_inj]
  -- `Stable k`: the iteration `k + 1` splits no class.
  let Stable : ℕ → Prop := fun k => ∀ a b, L k a = L k b → L (k + 1) a = L (k + 1) b
  have hN : ∀ k, Stable k → ∀ a b, N k a = N k b → N (k + 1) a = N (k + 1) b := by
    intro k hk a b hab
    rcases a with a | a <;> rcases b with b | b
    · exact nbhd_eq_nbhd (fun u u' => hk (.inl u) (.inl u')) hab
    · exact nbhd_eq_nbhd (fun u u' => hk (.inl u) (.inr u')) hab
    · exact nbhd_eq_nbhd (fun u u' => hk (.inr u) (.inl u')) hab
    · exact nbhd_eq_nbhd (fun u u' => hk (.inr u) (.inr u')) hab
  have hstable : ∀ k, Stable k → Stable (k + 1) := fun k hk a b hab =>
    (hiff (k + 1) a b).mpr ⟨hab, hN k hk a b ((hiff k a b).mp hab).2⟩
  have hdec : ∀ k, Stable k → ∀ j, T.DecidesAt (k + j) G₁ x₁ G₂ x₂ → T.DecidesAt k G₁ x₁ G₂ x₂ := by
    intro k hk j
    have hall : ∀ j, Stable (k + j) := fun j => by
      induction j with
      | zero => exact hk
      | succ j ih => exact hstable _ ih
    induction j with
    | zero => exact id
    | succ j ih =>
      intro hd
      refine ih fun h' => ?_
      exact hd (nodes_eq_nodes (fun u u' => hall j (.inl u) (.inr u')) h')
  -- An iteration that splits a class raises the number of the classes.
  have hcard : ∀ k, ¬ Stable k → #(univ.image (L k)) < #(univ.image (L (k + 1))) := by
    intro k hk
    simp only [Stable, not_forall] at hk
    obtain ⟨a, b, hab, hne⟩ := hk
    have hfac : Function.FactorsThrough (L k) (L (k + 1)) := fun a b h => ((hiff k a b).mp h).1
    let g := Function.extend (L (k + 1)) (L k) fun _ => L k a
    have hg : ∀ c, g (L (k + 1) c) = L k c := fun c => hfac.extend_apply _ c
    have himg : univ.image (L k) = (univ.image (L (k + 1))).image g := by
      rw [image_image]
      exact image_congr fun c _ => (hg c).symm
    rw [himg]
    refine lt_of_le_of_ne card_image_le fun he => hne ?_
    exact (card_image_iff.mp he) (mem_coe.mpr (mem_image_of_mem _ (mem_univ a)))
      (mem_coe.mpr (mem_image_of_mem _ (mem_univ b))) (by rw [hg, hg, hab])
  have hn : ∀ k, #(univ.image (L k)) ≤ Fintype.card V₁ + Fintype.card V₂ := fun k =>
    card_image_le.trans (by rw [card_univ, Fintype.card_sum])
  obtain ⟨k, hk, hs⟩ : ∃ k ≤ Fintype.card V₁ + Fintype.card V₂, Stable k := by
    by_contra hcon
    push Not at hcon
    have : ∀ k ≤ Fintype.card V₁ + Fintype.card V₂ + 1, k ≤ #(univ.image (L k)) := fun k => by
      induction k with
      | zero => exact fun _ => Nat.zero_le _
      | succ k ih => exact fun hk => (ih (by omega)).trans_lt (hcard k (hcon k (by omega)))
    exact absurd ((this _ le_rfl).trans (hn _)) (by omega)
  obtain ⟨j, hj⟩ := h
  exact ⟨k, hk, hdec k hs j (hj.mono (Nat.le_add_left j k))⟩

/-- **Theorem 3, a sufficient number of layers** (`gin:depth`). For graphs with at most `B` nodes, `2 B`
layers are enough, whatever the graphs. -/
theorem theorem3_depth {H : ℕ → Type u} (T : WLTest (H 0)) (N : GNN H)
    (hf : ∀ k, Function.Injective (N.aggregate k))
    (hφ : ∀ k, Function.Injective fun p : H k × N.A k => N.combine k p.1 p.2) {B K : ℕ}
    (hK : 2 * B ≤ K) {β : Type*} (readout : Multiset (H K) → β) (hr : Function.Injective readout)
    {G₁ : SimpleGraph V₁} {x₁ : V₁ → H 0} {G₂ : SimpleGraph V₂} {x₂ : V₂ → H 0}
    (h₁ : Fintype.card V₁ ≤ B) (h₂ : Fintype.card V₂ ≤ B) (h : ∃ k, T.DecidesAt k G₁ x₁ G₂ x₂) :
    N.embed readout G₁ x₁ ≠ N.embed readout G₂ x₂ := by
  obtain ⟨k, hk, hd⟩ := exists_decidesAt_le T G₁ x₁ G₂ x₂ h
  exact theorem3 T N hf hφ (hk.trans (by omega)) readout hr hd

end Iterations

end Gin
