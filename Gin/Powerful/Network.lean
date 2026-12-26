module

public import Gin.Powerful.Condition
public import Gin.Powerful.Countability
public import Gin.Powerful.Mlp
public import Gin.Powerful.Upper

/-! # Sections 4.1 and 4.2: the Graph Isomorphism Network -/

@[expose] public section

namespace Gin

open Finset Matrix

universe u v w

section Pairs

variable {α : Type u} {S : Set α} {B n : ℕ} {ε : ℝ} {e : α → Fin n → ℝ}

/-- The pairs of a feature and a multiset of at most `B` features, all in `S`. -/
def boundedPairs (S : Set α) (B : ℕ) : Set (α × Multiset α) :=
  {p | p.1 ∈ S ∧ (∀ x ∈ p.2, x ∈ S) ∧ p.2.card ≤ B}

theorem finite_boundedPairs (hS : S.Finite) (B : ℕ) : (boundedPairs S B).Finite :=
  (hS.prod (Multiset.finite_card_le_of_subset hS B)).subset fun _ hp => ⟨hp.1, hp.2⟩

/-- If the sums of the pairs are different, then so are the sums of the multisets. -/
theorem injOn_sumPool_of_pair
    (h : Set.InjOn (fun p : α × Multiset α => (1 + ε) • e p.1 + sumPool e p.2) (boundedPairs S B)) :
    Set.InjOn (sumPool e) {X | (∀ x ∈ X, x ∈ S) ∧ X.card ≤ B} := by
  rintro X ⟨hX, hXB⟩ Y ⟨hY, hYB⟩ hs
  have key : ∀ c ∈ S, X = Y := fun c hc => congrArg Prod.snd
    (h (show (c, X) ∈ _ from ⟨hc, hX, hXB⟩) (show (c, Y) ∈ _ from ⟨hc, hY, hYB⟩)
      (congrArg ((1 + ε) • e c + ·) hs))
  rcases X.empty_or_exists_mem with rfl | ⟨c, hc⟩
  · rcases Y.empty_or_exists_mem with rfl | ⟨c, hc⟩
    · rfl
    · exact key c (hY c hc)
  · exact key c (hX c hc)

end Pairs

section Simulation

variable {H : ℕ → Type u} {d : ℕ → ℕ} {ε : ℕ → ℝ} {B : ℕ}

/-- **Section 4.1, GIN computes every graph neural network** (`gin:universal`). Let the features of a
network, which start in a finite set, have codes such that `(1 + ε) c + ∑ x ∈ X, x` determines the pair of
the codes of a feature and of a multiset of features of at most `B` nodes. Then GIN, with multi-layer
perceptrons with two layers, computes the codes of the features of this network on all the graphs with
degrees at most `B`. -/
theorem exists_gin_feature_eq [Finite (H 0)] (N : GNN H) (E : ∀ k, H k → Fin (d k) → ℝ)
    (hE : ∀ k, Set.InjOn (fun p : H k × Multiset (H k) => (1 + ε k) • E k p.1 + sumPool (E k) p.2)
      (boundedPairs (N.space B k) B)) :
    ∃ mlp : ∀ k, (Fin (d k) → ℝ) → Fin (d (k + 1)) → ℝ, (∀ k, IsTwoLayerMLP (mlp k)) ∧
      ∀ {V : Type v} [Fintype V] (G : SimpleGraph V) (x : V → H 0),
        (∀ v, (G.neighborSet v).ncard ≤ B) →
        ∀ k v, (gin ε mlp).feature G (fun v => E 0 (x v)) k v = E k (N.feature G x k v) := by
  -- One perceptron computes `E (k + 1) ∘ φ` for the function `φ` of the layer.
  have key : ∀ k, ∃ F : (Fin (d k) → ℝ) → Fin (d (k + 1)) → ℝ, IsTwoLayerMLP F ∧
      ∀ p ∈ boundedPairs (N.space B k) B, F ((1 + ε k) • E k p.1 + sumPool (E k) p.2) =
        E (k + 1) (N.combine k p.1 (N.aggregate k p.2)) := fun k => by
    obtain ⟨φ, hφ⟩ := (hE k).exists_factor
      fun p => E (k + 1) (N.combine k p.1 (N.aggregate k p.2))
    obtain ⟨F, hF, h⟩ := exists_isTwoLayerMLP_eqOn
      ((finite_boundedPairs (finite_space N B k) B).image
        fun p => (1 + ε k) • E k p.1 + sumPool (E k) p.2) φ
    exact ⟨F, hF, fun p hp => (h _ ⟨p, hp, rfl⟩).trans (hφ p hp).symm⟩
  choose mlp hmlp h using key
  refine ⟨mlp, hmlp, fun {V} _ G x hG k => ?_⟩
  induction k with
  | zero => exact fun _ => rfl
  | succ k ih =>
    intro v
    have h1 : nbhd G ((gin ε mlp).feature G (fun v => E 0 (x v)) k) v =
        (nbhd G (N.feature G x k) v).map (E k) := by
      rw [show (gin ε mlp).feature G (fun v => E 0 (x v)) k = E k ∘ N.feature G x k from funext ih]
      exact (Multiset.map_map _ _ _).symm
    have h2 := h k (N.feature G x k v, nbhd G (N.feature G x k) v)
      ⟨feature_mem_space N hG x k v, fun a ha => by
        obtain ⟨u, -, rfl⟩ := mem_nbhd.mp ha
        exact feature_mem_space N hG x k u, (card_nbhd _ _ _).trans_le (hG v)⟩
    refine Eq.trans ?_ h2
    change mlp k ((1 + ε k) • (gin ε mlp).feature G (fun v => E 0 (x v)) k v +
      (nbhd G ((gin ε mlp).feature G (fun v => E 0 (x v)) k) v).sum) = _
    rw [ih v, h1]
    rfl

end Simulation

section Codes

variable {m : ℕ} {B : ℕ} {ε : ℕ → ℝ}

/-- The embedding of a graph by GIN as the sums of the codes. -/
theorem ginEmbed_eq_sumPool {V : Type v} [Fintype V] {H : ℕ → Type u} {d : ℕ → ℕ} {N : GNN H}
    {E : ∀ k, H k → Fin (d k) → ℝ} {mlp : ∀ k, (Fin (d k) → ℝ) → Fin (d (k + 1)) → ℝ}
    {G : SimpleGraph V} {x : V → H 0} {y : V → Fin (d 0) → ℝ}
    (h : ∀ k v, (gin ε mlp).feature G y k v = E k (N.feature G x k v)) (K : ℕ) (k : Fin (K + 1)) :
    ginEmbed ε mlp K G y k = N.embed (sumPool (E k)) G x := by
  rw [ginEmbed, GNN.embed, sumPool_nodes]
  exact Finset.sum_congr rfl fun v _ => h k v

instance finite_canonicalLabel_zero (𝒳 : Type u) [Finite 𝒳] :
    Finite (WLTest.canonicalLabel 𝒳 0) := ‹Finite 𝒳›

/-- When the sums of the codes tell apart the multisets of a set `𝒮`, two graphs with multisets of
features in `𝒮` have the same sum of the codes exactly when the test does not tell them apart. -/
theorem embed_ne_iff_decidesAt {V₁ V₂ : Type v} [Fintype V₁] [Fintype V₂] {n : ℕ} {𝒳 : Type}
    [Countable 𝒳] (T : WLTest 𝒳) {k : ℕ} {e : WLTest.canonicalLabel 𝒳 k → Fin n → ℝ}
    {𝒮 : Set (Multiset (WLTest.canonicalLabel 𝒳 k))} (he : Set.InjOn (sumPool e) 𝒮)
    {G₁ : SimpleGraph V₁} {x₁ : V₁ → 𝒳} {G₂ : SimpleGraph V₂} {x₂ : V₂ → 𝒳}
    (h₁ : nodes ((injectiveGNN 𝒳).feature G₁ x₁ k) ∈ 𝒮)
    (h₂ : nodes ((injectiveGNN 𝒳).feature G₂ x₂ k) ∈ 𝒮) :
    (injectiveGNN 𝒳).embed (sumPool e) G₁ x₁ ≠ (injectiveGNN 𝒳).embed (sumPool e) G₂ x₂ ↔
      T.DecidesAt k G₁ x₁ G₂ x₂ := by
  refine ⟨lemma2 T (injectiveGNN 𝒳) (sumPool e), fun h heq => ?_⟩
  obtain ⟨readout, hr⟩ := exists_injective_readout 𝒳 k Nat.one_pos
  refine theorem3 T (injectiveGNN 𝒳) (injectiveGNN_aggregate 𝒳) (injectiveGNN_combine 𝒳) le_rfl
    readout hr h (congrArg readout (he h₁ h₂ heq))

/-- The features of the nodes of a graph with degrees at most `B` are in the space of the features. -/
theorem mem_space_of_mem_nodes {V : Type v} [Fintype V] {H : ℕ → Type u} (N : GNN H) {G : SimpleGraph V}
    (hG : ∀ v, (G.neighborSet v).ncard ≤ B) (x : V → H 0) (k : ℕ) :
    ∀ a ∈ nodes (N.feature G x k), a ∈ N.space B k := fun a ha => by
  obtain ⟨u, rfl⟩ := mem_nodes.mp ha
  exact feature_mem_space N hG x k u

/-- The perceptrons of `gin_power`, with the codes of the features of the injective network that they
compute: the one-hot encodings of the input, then the function `f` of Corollary 6 on the space of the
features, which is countable by Lemma 4. -/
theorem exists_gin_codes (m B : ℕ) (hε : ∀ k, Irrational (ε k)) :
    ∃ (mlp : ∀ k, (Fin (width m (fun _ => 1) k) → ℝ) → Fin (width m (fun _ => 1) (k + 1)) → ℝ)
      (E : ∀ k, WLTest.canonicalLabel (Fin m) k → Fin (width m (fun _ => 1) k) → ℝ),
      (∀ k, IsTwoLayerMLP (mlp k)) ∧
      (∀ k, Set.InjOn (fun p : _ × Multiset (WLTest.canonicalLabel (Fin m) k) =>
        (1 + ε k) • E k p.1 + sumPool (E k) p.2) (boundedPairs ((injectiveGNN (Fin m)).space B k) B)) ∧
      ∀ {V : Type v} [Fintype V] (G : SimpleGraph V) (x : V → Fin m),
        (∀ v, (G.neighborSet v).ncard ≤ B) →
        ∀ k v, (gin ε mlp).feature G (fun v => oneHot (x v)) k v =
          E k ((injectiveGNN (Fin m)).feature G x k v) := by
  choose f hf using fun k =>
    exists_pair_injOn ((lemma4.{0, 0} (injectiveGNN (Fin m)) (k + 1)).1 B) (n := 1) Nat.one_pos B
  let E : ∀ k, WLTest.canonicalLabel (Fin m) k → Fin (width m (fun _ => 1) k) → ℝ
    | 0 => oneHot
    | k + 1 => f k
  have hE : ∀ k, Set.InjOn (fun p : _ × Multiset (WLTest.canonicalLabel (Fin m) k) =>
      (1 + ε k) • E k p.1 + sumPool (E k) p.2) (boundedPairs ((injectiveGNN (Fin m)).space B k) B)
    | 0 => (oneHot_pair_injective (hε 0)).injOn
    | k + 1 => hf k _ (hε (k + 1))
  obtain ⟨mlp, hmlp, h⟩ := exists_gin_feature_eq.{0, v} (injectiveGNN (Fin m)) E hE
  exact ⟨mlp, E, hmlp, hE, h⟩

/-- **Section 4.2, the power of GIN** (`gin:power`). Let the node features be one-hot encodings of `m`
values, and let each `ε^(k)` be irrational. There are multi-layer perceptrons with two layers such that, for
all graphs with at most `B` nodes and every number `K` of layers, GIN maps two graphs to different
embeddings if and only if the Weisfeiler–Lehman test decides within `K` iterations that they are not
isomorphic. The networks have one hidden feature for each node.

Departure from the paper: it says that GIN satisfies the conditions of Theorem 3, and its sum is not
injective on all multisets (`gin_aggregate_not_injective`). Theorem 3 is applied to a network with
injective functions, whose features GIN encodes on the graphs with at most `B` nodes, by Corollary 6. The
perceptrons take the exact values of the functions of Corollary 6 at finitely many points
(`exists_isTwoLayerMLP_eqOn`), where the paper cites the universal approximation theorem.

The paper has one-hot encodings of the input in Section 4.1, and multisets of bounded size in Corollary 6.
With sums over the neighbors and over the nodes, both the degrees and the number of nodes are bounded
here. A bound on the degrees is enough for perceptrons with more outputs (`gin_kernel`), and without any
bound the statement is false (`gin_not_all_graphs`). -/
theorem gin_power (T : WLTest (Fin m)) (B : ℕ) (hε : ∀ k, Irrational (ε k)) :
    ∃ mlp : ∀ k, (Fin (width m (fun _ => 1) k) → ℝ) → Fin (width m (fun _ => 1) (k + 1)) → ℝ,
      (∀ k, IsTwoLayerMLP (mlp k)) ∧
      ∀ {V₁ V₂ : Type v} [Fintype V₁] [Fintype V₂] (G₁ : SimpleGraph V₁) (x₁ : V₁ → Fin m)
        (G₂ : SimpleGraph V₂) (x₂ : V₂ → Fin m) (K : ℕ),
        Fintype.card V₁ ≤ B → Fintype.card V₂ ≤ B →
        (ginEmbed ε mlp K G₁ (fun v => oneHot (x₁ v)) ≠
            ginEmbed ε mlp K G₂ (fun v => oneHot (x₂ v)) ↔
          ∃ k ≤ K, T.DecidesAt k G₁ x₁ G₂ x₂) := by
  let N := injectiveGNN (Fin m)
  obtain ⟨mlp, E, hmlp, hE, h⟩ := exists_gin_codes.{v} m B hε
  refine ⟨mlp, hmlp, fun {V₁ V₂} _ _ G₁ x₁ G₂ x₂ K h₁ h₂ => ?_⟩
  have key : ∀ k : Fin (K + 1), ginEmbed ε mlp K G₁ (fun v => oneHot (x₁ v)) k ≠
      ginEmbed ε mlp K G₂ (fun v => oneHot (x₂ v)) k ↔ T.DecidesAt k G₁ x₁ G₂ x₂ := fun k => by
    have hd₁ : ∀ v, (G₁.neighborSet v).ncard ≤ B := fun v => (ncard_neighborSet_le G₁ v).trans h₁
    have hd₂ : ∀ v, (G₂.neighborSet v).ncard ≤ B := fun v => (ncard_neighborSet_le G₂ v).trans h₂
    rw [ginEmbed_eq_sumPool (h G₁ x₁ hd₁) K k, ginEmbed_eq_sumPool (h G₂ x₂ hd₂) K k]
    exact embed_ne_iff_decidesAt T (injOn_sumPool_of_pair (hE k))
      ⟨mem_space_of_mem_nodes N hd₁ x₁ k, (card_nodes _).trans_le h₁⟩
      ⟨mem_space_of_mem_nodes N hd₂ x₂ k, (card_nodes _).trans_le h₂⟩
  rw [Function.ne_iff]
  exact ⟨fun ⟨k, hk⟩ => ⟨k, Nat.lt_succ_iff.mp k.2, (key k).mp hk⟩,
    fun ⟨k, hk, hd⟩ => ⟨⟨k, Nat.lt_succ_iff.mpr hk⟩, (key ⟨k, _⟩).mpr hd⟩⟩

/-- **Section 4.1, GIN and the conditions of Theorem 3** (`gin:conditions`). The paper says that GIN
"provably satisfies the conditions in Theorem 3", and as printed this is false: the sum of a multiset is
not injective, whatever `ε` and the perceptrons, since `∅` and `{0}` have the same sum. What is injective
is a whole layer, on the pairs that occur in graphs of bounded degree (`gin_feature_eq_iff`). -/
theorem gin_aggregate_not_injective {d : ℕ → ℕ} (ε : ℕ → ℝ)
    (mlp : ∀ k, (Fin (d k) → ℝ) → Fin (d (k + 1)) → ℝ) (k : ℕ) :
    ¬ Function.Injective ((gin ε mlp).aggregate k) := fun h => by
  have h0 : (0 : Multiset (Fin (d k) → ℝ)).sum = ({0} : Multiset (Fin (d k) → ℝ)).sum := by simp
  have h1 : (0 : Multiset (Fin (d k) → ℝ)) = {0} := h h0
  simpa using congrArg Multiset.card h1

/-- **Section 4.1, the layers of GIN are injective** (`gin:layers`). With one-hot encodings of `m` values
and irrational `ε^(k)`, there are perceptrons such that GIN maps two nodes of graphs with degrees at most
`B` to the same feature if and only if they have the same Weisfeiler–Lehman label, after any number of
layers. By the argument of `maximal_iff_injective`, this says that each layer is injective on the pairs that
occur in these graphs. -/
theorem gin_feature_eq_iff (T : WLTest (Fin m)) (B : ℕ) (hε : ∀ k, Irrational (ε k)) :
    ∃ mlp : ∀ k, (Fin (width m (fun _ => 1) k) → ℝ) → Fin (width m (fun _ => 1) (k + 1)) → ℝ,
      (∀ k, IsTwoLayerMLP (mlp k)) ∧
      ∀ {V₁ V₂ : Type v} [Fintype V₁] [Fintype V₂] (G₁ : SimpleGraph V₁) (x₁ : V₁ → Fin m)
        (G₂ : SimpleGraph V₂) (x₂ : V₂ → Fin m),
        (∀ v, (G₁.neighborSet v).ncard ≤ B) → (∀ v, (G₂.neighborSet v).ncard ≤ B) →
        ∀ (k : ℕ) (v₁ : V₁) (v₂ : V₂),
          (gin ε mlp).feature G₁ (fun v => oneHot (x₁ v)) k v₁ =
              (gin ε mlp).feature G₂ (fun v => oneHot (x₂ v)) k v₂ ↔
            T.label G₁ x₁ k v₁ = T.label G₂ x₂ k v₂ := by
  let N := injectiveGNN (Fin m)
  obtain ⟨mlp, E, hmlp, hE, h⟩ := exists_gin_codes.{v} m B hε
  refine ⟨mlp, hmlp, fun G₁ x₁ G₂ x₂ h₁ h₂ k v₁ v₂ => ?_⟩
  rw [h G₁ x₁ h₁, h G₂ x₂ h₂]
  refine Iff.trans ⟨fun he => ?_, congrArg (E k)⟩
    (feature_eq_iff_label_eq T (injectiveGNN_aggregate _) (injectiveGNN_combine _) k v₁ v₂)
  exact congrArg Prod.fst (hE k
    (show (N.feature G₁ x₁ k v₁, 0) ∈ boundedPairs (N.space B k) B from
      ⟨feature_mem_space N h₁ x₁ k v₁, by simp, by simp⟩)
    (show (N.feature G₂ x₂ k v₂, 0) ∈ boundedPairs (N.space B k) B from
      ⟨feature_mem_space N h₂ x₂ k v₂, by simp, by simp⟩)
    (congrArg (fun y => (1 + ε k) • y + sumPool (E k) 0) he))

/-- **Section 4.2, the upper bound for GIN** (`gin:readout-upper`). Lemma 2 for the readout of Equation
(4.2), which reads all the layers: if a GIN, with any `ε` and any functions in the place of the
perceptrons, maps two graphs to different embeddings, then the Weisfeiler–Lehman test decides within `K`
iterations that they are not isomorphic. -/
theorem exists_decidesAt_of_ginEmbed_ne {V₁ : Type v} {V₂ : Type w} [Fintype V₁] [Fintype V₂]
    {d : ℕ → ℕ} (T : WLTest (Fin (d 0) → ℝ)) (ε : ℕ → ℝ)
    (mlp : ∀ k, (Fin (d k) → ℝ) → Fin (d (k + 1)) → ℝ) {K : ℕ} {G₁ : SimpleGraph V₁}
    {x₁ : V₁ → Fin (d 0) → ℝ} {G₂ : SimpleGraph V₂} {x₂ : V₂ → Fin (d 0) → ℝ}
    (h : ginEmbed ε mlp K G₁ x₁ ≠ ginEmbed ε mlp K G₂ x₂) :
    ∃ k ≤ K, T.DecidesAt k G₁ x₁ G₂ x₂ := by
  obtain ⟨k, hk⟩ := Function.ne_iff.mp h
  exact ⟨k, Nat.lt_succ_iff.mp k.2, lemma2 T (gin ε mlp) Multiset.sum hk⟩

/-- **Section 4.1, GIN is maximally powerful** (`gin:maximal-power`). With the perceptrons of `gin_power`,
GIN tells apart every two graphs with at most `B` nodes that any graph neural network with the same input
and the same number of layers tells apart, whatever its layers and its readout. -/
theorem gin_maximally_powerful (B : ℕ) (hε : ∀ k, Irrational (ε k)) :
    ∃ mlp : ∀ k, (Fin (width m (fun _ => 1) k) → ℝ) → Fin (width m (fun _ => 1) (k + 1)) → ℝ,
      (∀ k, IsTwoLayerMLP (mlp k)) ∧
      ∀ {V₁ V₂ : Type v} [Fintype V₁] [Fintype V₂] (G₁ : SimpleGraph V₁) (x₁ : V₁ → Fin m)
        (G₂ : SimpleGraph V₂) (x₂ : V₂ → Fin m), Fintype.card V₁ ≤ B → Fintype.card V₂ ≤ B →
        ∀ {H : ℕ → Type u} (N : GNN H) (e : Fin m → H 0) {K : ℕ} {β : Type w}
          (readout : Multiset (H K) → β),
          N.embed readout G₁ (fun v => e (x₁ v)) ≠ N.embed readout G₂ (fun v => e (x₂ v)) →
          ginEmbed ε mlp K G₁ (fun v => oneHot (x₁ v)) ≠
            ginEmbed ε mlp K G₂ (fun v => oneHot (x₂ v)) := by
  let T := WLTest.canonical (Fin m)
  obtain ⟨mlp, hmlp, h⟩ := gin_power T B hε
  refine ⟨mlp, hmlp, fun {V₁ V₂} _ _ G₁ x₁ G₂ x₂ h₁ h₂ {H} N e {K} {β} readout hN =>
    (h G₁ x₁ G₂ x₂ K h₁ h₂).mpr ⟨K, le_rfl, ?_⟩⟩
  -- The labels of the encoded features are functions of the labels of the features.
  have h1 := lemma2 (WLTest.canonical (H 0)) N readout hN
  refine fun hl => h1 (nodes_eq_nodes (fun v₁ v₂ => ?_) hl)
  have key : ∀ k (v₁ : V₁) (v₂ : V₂), T.label G₁ x₁ k v₁ = T.label G₂ x₂ k v₂ →
      (WLTest.canonical (H 0)).label G₁ (fun v => e (x₁ v)) k v₁ =
        (WLTest.canonical (H 0)).label G₂ (fun v => e (x₂ v)) k v₂ := fun k => by
    induction k with
    | zero => exact fun _ _ h => congrArg e h
    | succ k ih =>
      intro v₁ v₂ h
      obtain ⟨h1, h2⟩ := T.label_succ_eq_iff.mp h
      exact (WLTest.canonical (H 0)).label_succ_eq_iff.mpr ⟨ih v₁ v₂ h1, nbhd_eq_nbhd ih h2⟩
  exact key K v₁ v₂

/-- The elements of a finite set can be numbered. -/
theorem exists_injOn_fin {α : Type u} {S : Set α} (hS : S.Finite) :
    ∃ (n : ℕ) (i : α → Fin (n + 1)), Set.InjOn i S := by
  classical
  have := hS.fintype
  let e := Fintype.equivFin S
  refine ⟨Fintype.card S, fun a => if h : a ∈ S then (e ⟨a, h⟩).castSucc else Fin.last _,
    fun a ha b hb h => ?_⟩
  simp only [dite_eq_left ha, dite_eq_left hb] at h
  exact congrArg Subtype.val (e.injective (Fin.castSucc_injective _ h))

/-- The inner product of two sums of one-hot encodings is the number of pairs with the same value. -/
theorem sum_oneHot_dotProduct {V₁ : Type v} {V₂ : Type w} [Fintype V₁] [Fintype V₂] {n : ℕ}
    (i₁ : V₁ → Fin n) (i₂ : V₂ → Fin n) :
    (∑ v, oneHot (i₁ v)) ⬝ᵥ (∑ v, oneHot (i₂ v)) =
      (#{p : V₁ × V₂ | i₁ p.1 = i₂ p.2} : ℝ) := by
  rw [sum_dotProduct, Finset.card_filter, Fintype.sum_prod_type]
  push_cast
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [dotProduct_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [oneHot, single_dotProduct, one_mul, oneHot, Pi.single_apply]

/-- **Section 4.2, the test and the subtree kernel** (`gin:kernel`). With the same inputs as in
`gin_power`, there are perceptrons such that, for all graphs with degrees at most `B` and any number of
nodes, GIN maps two graphs to different embeddings if and only if the Weisfeiler–Lehman test decides
within `K` iterations that they are not isomorphic, and the inner product of their embeddings is the
Weisfeiler–Lehman subtree kernel.

Departure from the paper: it derives the claim from Theorem 3 and Corollary 6. The codes `N^(-Z x)` of
Corollary 6 tell the labels apart, but the inner product counts the pairs of equal labels only when the
codes of the labels are orthonormal. The perceptrons compute one-hot encodings here, whose sums are
injective for the reason that the paper gives for the first layer (`oneHot_pair_injective`). -/
theorem gin_kernel (T : WLTest (Fin m)) (B : ℕ) (hε : ∀ k, Irrational (ε k)) :
    ∃ (d : ℕ → ℕ) (mlp : ∀ k, (Fin (width m d k) → ℝ) → Fin (width m d (k + 1)) → ℝ),
      (∀ k, IsTwoLayerMLP (mlp k)) ∧
      ∀ {V₁ V₂ : Type v} [Fintype V₁] [Fintype V₂] (G₁ : SimpleGraph V₁) (x₁ : V₁ → Fin m)
        (G₂ : SimpleGraph V₂) (x₂ : V₂ → Fin m) (K : ℕ),
        (∀ v, (G₁.neighborSet v).ncard ≤ B) → (∀ v, (G₂.neighborSet v).ncard ≤ B) →
        (ginEmbed ε mlp K G₁ (fun v => oneHot (x₁ v)) ≠
            ginEmbed ε mlp K G₂ (fun v => oneHot (x₂ v)) ↔ ∃ k ≤ K, T.DecidesAt k G₁ x₁ G₂ x₂) ∧
        ∑ k, ginEmbed ε mlp K G₁ (fun v => oneHot (x₁ v)) k ⬝ᵥ
            ginEmbed ε mlp K G₂ (fun v => oneHot (x₂ v)) k = T.kernel K G₁ x₁ G₂ x₂ := by
  classical
  let N := injectiveGNN (Fin m)
  -- The codes are the one-hot encodings of the numbers of the features.
  choose n j hj using fun k => exists_injOn_fin (finite_space N B (k + 1))
  let i : ∀ k, WLTest.canonicalLabel (Fin m) k → Fin (width m (fun k => n k + 1) k)
    | 0 => id
    | k + 1 => j k
  have hi : ∀ k, Set.InjOn (i k) (N.space B k)
    | 0 => Set.injOn_id _
    | k + 1 => hj k
  have hE : ∀ k, Set.InjOn (fun p : _ × Multiset (WLTest.canonicalLabel (Fin m) k) =>
      (1 + ε k) • oneHot (i k p.1) + sumPool (fun a => oneHot (i k a)) p.2)
      (boundedPairs (N.space B k) B) := fun k => by
    rintro ⟨c, X⟩ ⟨hc, hX, -⟩ ⟨c', X'⟩ ⟨hc', hX', -⟩ h
    simp only [← sumPool_map oneHot (i k)] at h
    obtain ⟨h1, h2⟩ := Prod.mk.inj (oneHot_pair_injective (hε k) (a₁ := (i k c, X.map (i k)))
      (a₂ := (i k c', X'.map (i k))) h)
    refine Prod.ext (hi k hc hc' h1) ?_
    have := Multiset.map_eq_map_of_imp (h := id) (h' := id) h2
      fun a ha b hb hab => hi k (hX a ha) (hX' b hb) hab
    simpa using this
  obtain ⟨mlp, hmlp, h⟩ := exists_gin_feature_eq.{0, v} N (fun k a => oneHot (i k a)) hE
  -- The sums of the encodings tell apart the multisets of features of any size.
  have hsum : ∀ k, Set.InjOn (sumPool fun a => oneHot (i k a)) {X | ∀ x ∈ X, x ∈ N.space B k} := fun k => by
    intro X hX X' hX' hs
    simp only [← sumPool_map oneHot (i k)] at hs
    have := Multiset.map_eq_map_of_imp (h := id) (h' := id) (sumPool_oneHot_injective hs)
      fun a ha b hb hab => hi k (hX a ha) (hX' b hb) hab
    simpa using this
  refine ⟨_, mlp, hmlp, fun {V₁ V₂} _ _ G₁ x₁ G₂ x₂ K h₁ h₂ => ⟨?_, ?_⟩⟩
  · have key : ∀ k : Fin (K + 1), ginEmbed ε mlp K G₁ (fun v => oneHot (x₁ v)) k ≠
        ginEmbed ε mlp K G₂ (fun v => oneHot (x₂ v)) k ↔ T.DecidesAt k G₁ x₁ G₂ x₂ := fun k => by
      have e₁ : ginEmbed ε mlp K G₁ (fun v => oneHot (x₁ v)) k =
          N.embed (sumPool fun a => oneHot (i k a)) G₁ x₁ :=
        ginEmbed_eq_sumPool (E := fun k a => oneHot (i k a)) (h G₁ x₁ h₁) K k
      have e₂ : ginEmbed ε mlp K G₂ (fun v => oneHot (x₂ v)) k =
          N.embed (sumPool fun a => oneHot (i k a)) G₂ x₂ :=
        ginEmbed_eq_sumPool (E := fun k a => oneHot (i k a)) (h G₂ x₂ h₂) K k
      rw [e₁, e₂]
      exact embed_ne_iff_decidesAt T (hsum k) (mem_space_of_mem_nodes N h₁ x₁ k)
        (mem_space_of_mem_nodes N h₂ x₂ k)
    rw [Function.ne_iff]
    exact ⟨fun ⟨k, hk⟩ => ⟨k, Nat.lt_succ_iff.mp k.2, (key k).mp hk⟩,
      fun ⟨k, hk, hd⟩ => ⟨⟨k, Nat.lt_succ_iff.mpr hk⟩, (key ⟨k, _⟩).mpr hd⟩⟩
  rw [WLTest.kernel, ← Fin.sum_univ_eq_sum_range
    (fun k => #{p : V₁ × V₂ | T.label G₁ x₁ k p.1 = T.label G₂ x₂ k p.2})]
  push_cast
  refine Finset.sum_congr rfl fun k _ => ?_
  have e₁ : ginEmbed ε mlp K G₁ (fun v => oneHot (x₁ v)) k =
      ∑ v, oneHot (i k (N.feature G₁ x₁ k v)) := Finset.sum_congr rfl fun v _ => h G₁ x₁ h₁ k v
  have e₂ : ginEmbed ε mlp K G₂ (fun v => oneHot (x₂ v)) k =
      ∑ v, oneHot (i k (N.feature G₂ x₂ k v)) := Finset.sum_congr rfl fun v _ => h G₂ x₂ h₂ k v
  rw [e₁, e₂, sum_oneHot_dotProduct]
  congr 2
  ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  -- Same number, same feature, same label.
  exact Iff.trans
    ⟨fun hp => hi k (feature_mem_space N h₁ x₁ k p.1) (feature_mem_space N h₂ x₂ k p.2) hp,
      congrArg (i k)⟩
    (feature_eq_iff_label_eq T (injectiveGNN_aggregate _) (injectiveGNN_combine _) k p.1 p.2)

end Codes

end Gin
