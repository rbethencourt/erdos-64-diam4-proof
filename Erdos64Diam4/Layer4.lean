module

public import Erdos64Diam4.Layers

/-!
# Layer `L₄` Degeneracy via Max-Cut and the Forbidden 16-Vertex Tree

Proves `sum_deg_L4_le`: under `NoC4 G`, `NoC8 G`, and `NoC16 G`,
$$\sum_{v \in L_4} \deg_{L_4}(v) \le 16 |L_4|.$$

The proof has three self-contained steps:
1. **Max-Cut** (`exists_max_cut_bipartition` from `Basic.lean`): find a bipartition `(A, B)` of `L₄`
   whose crossing subgraph `H_cut` has at least half the internal degree sum of `G[L₄]`.
2. **4-Degeneracy of `H_cut`** (`exists_tree16_of_noC4_bip_minDeg_ge_five`): any nonempty subset
   `T ⊆ L₄` with `H_cut`-minimum degree ≥ 5 embeds the 16-vertex tree `Path₁₂ + teeth(0, 6, 12)`
   with vertices `w0..w15`.
3. **11-Step Forbidden Tree Contradiction** (`no_tree16_in_L4`): no embedding of
   `Path₁₂ + teeth(0, 6, 12)` into `L₄` can avoid `C₄`, `C₈`, and `C₁₆`.
-/

@[expose] public section

namespace Erdos64Diam4

variable {V : Type*} {G : SimpleGraph V}

/-! ### Step 1: Greedy Embedding of the 16-Vertex Tree in a `NoC4` Bipartite Graph with `δ ≥ 5` -/

/-- Under `NoC4 G`, if every vertex in `S` is adjacent to `c ≠ u`, then `u` is adjacent to
at most one vertex of `S`. -/
private lemma star_inter_card_le_one [DecidableEq V] [DecidableRel G.Adj]
    (h4 : NoC4 G) {u c : V} (huc : u ≠ c) {N S : Finset V}
    (hN : ∀ x ∈ N, G.Adj u x) (hS : ∀ x ∈ S, G.Adj c x) :
    (N ∩ S).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro a ha b hb
  by_contra hab
  have hau : G.Adj u a := hN a (Finset.mem_inter.mp ha).1
  have hbu : G.Adj u b := hN b (Finset.mem_inter.mp hb).1
  have hac : G.Adj c a := hS a (Finset.mem_inter.mp ha).2
  have hbc : G.Adj c b := hS b (Finset.mem_inter.mp hb).2
  exact h4 huc hab hau hac.symm hbc hbu.symm

/--
In a `NoC4` bipartite graph between disjoint sets `A` and `B`, any nonempty subset `T ⊆ A ∪ B`
with bipartite minimum degree ≥ 5 contains an embedding of the 16-vertex tree
`Path₁₂ + teeth(0, 6, 12)`:
- Path `w0 - w1 - w2 - w3 - w4 - w5 - w6 - w7 - w8 - w9 - w10 - w11 - w12`
- Teeth `w0 - w13`, `w6 - w14`, `w12 - w15`
with `w0, w2, w4, w6, w8, w10, w12 ∈ A` (pairwise distinct) and
`w1, w3, w5, w7, w9, w11, w13, w14, w15 ∈ B` (pairwise distinct).
-/
theorem exists_tree16_of_noC4_bip_minDeg_ge_five [DecidableEq V] [DecidableRel G.Adj]
    (h4 : NoC4 G) {A B T : Finset V} (hdisj : Disjoint A B)
    (hTsub : T ⊆ A ∪ B) (hne : T.Nonempty)
    (hmin : ∀ v ∈ T, 5 ≤ (T.filter (fun u => G.Adj v u ∧ ((v ∈ A ∧ u ∈ B) ∨ (v ∈ B ∧ u ∈ A)))).card) :
    ∃ w : Fin 16 → V,
      (∀ i : Fin 16, w i ∈ T) ∧
      Function.Injective w ∧
      G.Adj (w 0) (w 1) ∧ G.Adj (w 1) (w 2) ∧ G.Adj (w 2) (w 3) ∧ G.Adj (w 3) (w 4) ∧
      G.Adj (w 4) (w 5) ∧ G.Adj (w 5) (w 6) ∧ G.Adj (w 6) (w 7) ∧ G.Adj (w 7) (w 8) ∧
      G.Adj (w 8) (w 9) ∧ G.Adj (w 9) (w 10) ∧ G.Adj (w 10) (w 11) ∧ G.Adj (w 11) (w 12) ∧
      G.Adj (w 0) (w 13) ∧ G.Adj (w 6) (w 14) ∧ G.Adj (w 12) (w 15) := by
  let R (v u : V) : Prop := G.Adj v u ∧ ((v ∈ A ∧ u ∈ B) ∨ (v ∈ B ∧ u ∈ A))
  have hne_AB : ∀ {a b : V}, a ∈ A → b ∈ B → a ≠ b :=
    fun ha hb h => Finset.disjoint_left.mp hdisj ha (h ▸ hb)
  have hstepA : ∀ {a : V}, a ∈ T → a ∈ A →
      ∀ F : Finset V, ((T.filter (R a)) ∩ F).card < 5 →
        ∃ b ∈ T, b ∈ B ∧ G.Adj a b ∧ b ∉ F := by
    intro a haT haA F hF
    obtain ⟨b, hbf, hbNF⟩ := exists_mem_sdiff_of_card_lt
      (B := (T.filter (R a)) ∩ F) (A := T.filter (R a)) (lt_of_lt_of_le hF (hmin a haT))
    obtain ⟨hbT, hab, hside⟩ := Finset.mem_filter.mp hbf
    have hbB : b ∈ B := by
      rcases hside with ⟨_, hbB⟩ | ⟨haB, _⟩
      · exact hbB
      · exact absurd haA (Finset.disjoint_right.mp hdisj haB)
    have hbF : b ∉ F := fun hm => hbNF (Finset.mem_inter.mpr ⟨hbf, hm⟩)
    exact ⟨b, hbT, hbB, hab, hbF⟩
  have hstepB : ∀ {b : V}, b ∈ T → b ∈ B →
      ∀ F : Finset V, ((T.filter (R b)) ∩ F).card < 5 →
        ∃ a ∈ T, a ∈ A ∧ G.Adj b a ∧ a ∉ F := by
    intro b hbT hbB F hF
    obtain ⟨a, haf, haNF⟩ := exists_mem_sdiff_of_card_lt
      (B := (T.filter (R b)) ∩ F) (A := T.filter (R b)) (lt_of_lt_of_le hF (hmin b hbT))
    obtain ⟨haT, hba, hside⟩ := Finset.mem_filter.mp haf
    have haA : a ∈ A := by
      rcases hside with ⟨hbA, _⟩ | ⟨_, haA⟩
      · exact absurd hbB (Finset.disjoint_left.mp hdisj hbA)
      · exact haA
    have haF : a ∉ F := fun hm => haNF (Finset.mem_inter.mpr ⟨haf, hm⟩)
    exact ⟨a, haT, haA, hba, haF⟩
  have hcard_inter_le : ∀ (X F : Finset V), (X ∩ F).card ≤ F.card :=
    fun X F => Finset.card_le_card Finset.inter_subset_right
  -- Place w6 ∈ A
  have hw6_ex : ∃ w6 ∈ T, w6 ∈ A := by
    obtain ⟨v, hvT⟩ := hne
    rcases Finset.mem_union.mp (hTsub hvT) with hvA | hvB
    · exact ⟨v, hvT, hvA⟩
    · obtain ⟨a, haT, haA, _, _⟩ := hstepB hvT hvB ∅ (by simp)
      exact ⟨a, haT, haA⟩
  obtain ⟨w6, hw6T, hw6A⟩ := hw6_ex
  -- Place w5, w7, w14 ∈ B adjacent to w6
  obtain ⟨w5, hw5T, hw5B, h65, _⟩ := hstepA hw6T hw6A ∅ (by simp)
  obtain ⟨w7, hw7T, hw7B, h67, hw7n⟩ := hstepA hw6T hw6A {w5}
    (lt_of_le_of_lt (hcard_inter_le _ _) (by simp))
  have h75 : w7 ≠ w5 := by simpa using hw7n
  obtain ⟨w14, hw14T, hw14B, h6_14, hw14n⟩ := hstepA hw6T hw6A {w5, w7}
    (lt_of_le_of_lt (hcard_inter_le _ _) (lt_of_le_of_lt Finset.card_le_two (by omega)))
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or, ← ne_eq] at hw14n
  obtain ⟨h14_5, h14_7⟩ := hw14n
  -- Place left branch: w4, w3, w2, w1, w0, w13
  obtain ⟨w4, hw4T, hw4A, h54, hw4n⟩ := hstepB hw5T hw5B {w6}
    (lt_of_le_of_lt (hcard_inter_le _ _) (by simp))
  have h46 : w4 ≠ w6 := by simpa using hw4n
  obtain ⟨w3, hw3T, hw3B, h43, hw3n⟩ := hstepA hw4T hw4A {w5, w7, w14}
    (lt_of_le_of_lt (hcard_inter_le _ _) (lt_of_le_of_lt Finset.card_le_three (by omega)))
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or, ← ne_eq] at hw3n
  obtain ⟨h35, h37, h3_14⟩ := hw3n
  obtain ⟨w2, hw2T, hw2A, h32, hw2n⟩ := hstepB hw3T hw3B {w4, w6}
    (lt_of_le_of_lt (hcard_inter_le _ _) (lt_of_le_of_lt Finset.card_le_two (by omega)))
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or, ← ne_eq] at hw2n
  obtain ⟨h24, h26⟩ := hw2n
  obtain ⟨w1, hw1T, hw1B, h21, hw1n⟩ := hstepA hw2T hw2A {w3, w5, w7, w14}
    (lt_of_le_of_lt (hcard_inter_le _ _) (by
      have : ({w3, w5, w7, w14} : Finset V).card ≤ 4 := by
        calc ({w3, w5, w7, w14} : Finset V).card ≤ ({w5, w7, w14} : Finset V).card + 1 :=
              Finset.card_insert_le _ _
          _ ≤ 3 + 1 := Nat.add_le_add_right Finset.card_le_three 1
      omega))
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or, ← ne_eq] at hw1n
  obtain ⟨h13, h15, h17, h1_14⟩ := hw1n
  obtain ⟨w0, hw0T, hw0A, h10, hw0n⟩ := hstepB hw1T hw1B {w2, w4, w6}
    (lt_of_le_of_lt (hcard_inter_le _ _) (lt_of_le_of_lt Finset.card_le_three (by omega)))
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or, ← ne_eq] at hw0n
  obtain ⟨h02, h04, h06⟩ := hw0n
  -- For w13 ∈ N(w0) avoiding {w1, w3, w5, w7, w14}: ¬ Adj w0 w3 (else C4 [w0, w1, w2, w3])!
  have h0n3 : ¬ G.Adj w0 w3 := fun h => h4 h02 h13 h10.symm h21.symm h32.symm h.symm
  obtain ⟨w13, hw13T, hw13B, h0_13, hw13n⟩ := hstepA hw0T hw0A {w1, w3, w5, w7, w14} (by
    have hsub : (T.filter (R w0)) ∩ {w1, w3, w5, w7, w14} ⊆ {w1, w5, w7, w14} := by
      intro u hu
      simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hu ⊢
      rcases hu with ⟨⟨_, h0u, _⟩, rfl | rfl | rfl | rfl | rfl⟩
      · exact Or.inl rfl
      · exact absurd h0u h0n3
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
    have hc4 : ({w1, w5, w7, w14} : Finset V).card ≤ 4 := by
      calc ({w1, w5, w7, w14} : Finset V).card ≤ ({w5, w7, w14} : Finset V).card + 1 :=
            Finset.card_insert_le _ _
        _ ≤ 3 + 1 := Nat.add_le_add_right Finset.card_le_three 1
    exact lt_of_le_of_lt (le_trans (Finset.card_le_card hsub) hc4) (by omega))
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or, ← ne_eq] at hw13n
  obtain ⟨h13_1, h13_3, h13_5, h13_7, h13_14⟩ := hw13n
  -- Place right branch: w8, w9, w10, w11, w12, w15
  obtain ⟨w8, hw8T, hw8A, h78, hw8n⟩ := hstepB hw7T hw7B {w0, w2, w4, w6}
    (lt_of_le_of_lt (hcard_inter_le _ _) (by
      have : ({w0, w2, w4, w6} : Finset V).card ≤ 4 := by
        calc ({w0, w2, w4, w6} : Finset V).card ≤ ({w2, w4, w6} : Finset V).card + 1 :=
              Finset.card_insert_le _ _
          _ ≤ 3 + 1 := Nat.add_le_add_right Finset.card_le_three 1
      omega))
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or, ← ne_eq] at hw8n
  obtain ⟨h80, h82, h84, h86⟩ := hw8n
  -- For w9 ∈ N(w8) avoiding {w1, w3, w5, w7, w13, w14}: ¬ Adj w8 w5 and ¬ Adj w8 w14 (C4 with w6, w7)!
  have h8n5 : ¬ G.Adj w8 w5 := fun h => h4 h86 h75 h78.symm h67.symm h65 h.symm
  have h8n14 : ¬ G.Adj w8 w14 := fun h => h4 h86 h14_7.symm h78.symm h67.symm h6_14 h.symm
  obtain ⟨w9, hw9T, hw9B, h89, hw9n⟩ := hstepA hw8T hw8A {w1, w3, w5, w7, w13, w14} (by
    have hsub : (T.filter (R w8)) ∩ {w1, w3, w5, w7, w13, w14} ⊆ {w1, w3, w7, w13} := by
      intro u hu
      simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hu ⊢
      rcases hu with ⟨⟨_, h8u, _⟩, rfl | rfl | rfl | rfl | rfl | rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact absurd h8u h8n5
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
      · exact absurd h8u h8n14
    have hc4 : ({w1, w3, w7, w13} : Finset V).card ≤ 4 := by
      calc ({w1, w3, w7, w13} : Finset V).card ≤ ({w3, w7, w13} : Finset V).card + 1 :=
            Finset.card_insert_le _ _
        _ ≤ 3 + 1 := Nat.add_le_add_right Finset.card_le_three 1
    exact lt_of_le_of_lt (le_trans (Finset.card_le_card hsub) hc4) (by omega))
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or, ← ne_eq] at hw9n
  obtain ⟨h91, h93, h95, h97, h9_13, h9_14⟩ := hw9n
  -- For w10 ∈ N(w9) avoiding {w0, w2, w4, w6, w8}: ¬ Adj w9 w6 (else C4 [w9, w8, w7, w6])!
  have h9n6 : ¬ G.Adj w9 w6 := fun h => h4 h97 h86 h89.symm h78.symm h67.symm h.symm
  obtain ⟨w10, hw10T, hw10A, h9_10, hw10n⟩ := hstepB hw9T hw9B {w0, w2, w4, w6, w8} (by
    have hsub : (T.filter (R w9)) ∩ {w0, w2, w4, w6, w8} ⊆ {w0, w2, w4, w8} := by
      intro u hu
      simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hu ⊢
      rcases hu with ⟨⟨_, h9u, _⟩, rfl | rfl | rfl | rfl | rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact absurd h9u h9n6
      · exact Or.inr (Or.inr (Or.inr rfl))
    have hc4 : ({w0, w2, w4, w8} : Finset V).card ≤ 4 := by
      calc ({w0, w2, w4, w8} : Finset V).card ≤ ({w2, w4, w8} : Finset V).card + 1 :=
            Finset.card_insert_le _ _
        _ ≤ 3 + 1 := Nat.add_le_add_right Finset.card_le_three 1
    exact lt_of_le_of_lt (le_trans (Finset.card_le_card hsub) hc4) (by omega))
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or, ← ne_eq] at hw10n
  obtain ⟨h10_0, h10_2, h10_4, h10_6, h10_8⟩ := hw10n
  -- For w11 ∈ N(w10) avoiding {w1, w3, w5, w7, w9, w13, w14}:
  --   ¬ Adj w10 w7 (C4 [w10, w9, w8, w7]),
  --   |N(w10) ∩ {w5, w14}| ≤ 1 (star at w6), |N(w10) ∩ {w1, w13}| ≤ 1 (star at w0), |{w3, w9}| ≤ 2!
  have h10n7 : ¬ G.Adj w10 w7 := fun h => h4 h10_8 h97 h9_10.symm h89.symm h78.symm h.symm
  obtain ⟨w11, hw11T, hw11B, h10_11, hw11n⟩ := hstepA hw10T hw10A {w1, w3, w5, w7, w9, w13, w14} (by
    let N10 := T.filter (R w10)
    have hN10 : ∀ x ∈ N10, G.Adj w10 x := fun x hx => (Finset.mem_filter.mp hx).2.1
    have hsub : N10 ∩ {w1, w3, w5, w7, w9, w13, w14} ⊆
        (N10 ∩ {w5, w14}) ∪ ((N10 ∩ {w1, w13}) ∪ {w3, w9}) := by
      intro u hu
      obtain ⟨huN, huF⟩ := Finset.mem_inter.mp hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at huF
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      rcases huF with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inr (Or.inl ⟨huN, Or.inl rfl⟩)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inl ⟨huN, Or.inl rfl⟩
      · exact absurd (hN10 _ huN) h10n7
      · exact Or.inr (Or.inr (Or.inr rfl))
      · exact Or.inr (Or.inl ⟨huN, Or.inr rfl⟩)
      · exact Or.inl ⟨huN, Or.inr rfl⟩
    have hc1 : (N10 ∩ {w5, w14}).card ≤ 1 := star_inter_card_le_one h4 h10_6 hN10 (by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption)
    have hc2 : (N10 ∩ {w1, w13}).card ≤ 1 := star_inter_card_le_one h4 h10_0 hN10 (by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact h10.symm
      · exact h0_13)
    have hc3 : ({w3, w9} : Finset V).card ≤ 2 := Finset.card_le_two
    have hle := le_trans (Finset.card_le_card hsub)
      (le_trans (Finset.card_union_le _ _)
        (Nat.add_le_add_left (Finset.card_union_le _ _) _))
    change (N10 ∩ {w1, w3, w5, w7, w9, w13, w14}).card < 5
    omega)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or, ← ne_eq] at hw11n
  obtain ⟨h11_1, h11_3, h11_5, h11_7, h11_9, h11_13, h11_14⟩ := hw11n
  -- For w12 ∈ N(w11) avoiding {w0, w2, w4, w6, w8, w10}:
  --   ¬ Adj w11 w8 (C4 [w11, w10, w9, w8]),
  --   |N(w11) ∩ {w0, w2}| ≤ 1 (star at w1), |{w4, w6, w10}| ≤ 3!
  have h11n8 : ¬ G.Adj w11 w8 := fun h => h4 h11_9 h10_8 h10_11.symm h9_10.symm h89.symm h.symm
  obtain ⟨w12, hw12T, hw12A, h11_12, hw12n⟩ := hstepB hw11T hw11B {w0, w2, w4, w6, w8, w10} (by
    let N11 := T.filter (R w11)
    have hN11 : ∀ x ∈ N11, G.Adj w11 x := fun x hx => (Finset.mem_filter.mp hx).2.1
    have hsub : N11 ∩ {w0, w2, w4, w6, w8, w10} ⊆ (N11 ∩ {w0, w2}) ∪ {w4, w6, w10} := by
      intro u hu
      obtain ⟨huN, huF⟩ := Finset.mem_inter.mp hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at huF
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      rcases huF with rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inl ⟨huN, Or.inl rfl⟩
      · exact Or.inl ⟨huN, Or.inr rfl⟩
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact absurd (hN11 _ huN) h11n8
      · exact Or.inr (Or.inr (Or.inr rfl))
    have hc1 : (N11 ∩ {w0, w2}).card ≤ 1 := star_inter_card_le_one h4 h11_1 hN11 (by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact h10
      · exact h21.symm)
    have hc2 : ({w4, w6, w10} : Finset V).card ≤ 3 := Finset.card_le_three
    have hle := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
    change (N11 ∩ {w0, w2, w4, w6, w8, w10}).card < 5
    omega)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or, ← ne_eq] at hw12n
  obtain ⟨h12_0, h12_2, h12_4, h12_6, h12_8, h12_10⟩ := hw12n
  -- For w15 ∈ N(w12) avoiding {w1, w3, w5, w7, w9, w11, w13, w14}:
  --   ¬ Adj w12 w9 (C4 [w12, w11, w10, w9]),
  --   |N(w12) ∩ {w5, w7, w14}| ≤ 1 (star at w6), |N(w12) ∩ {w1, w13}| ≤ 1 (star at w0), |{w3, w11}| ≤ 2!
  have h12n9 : ¬ G.Adj w12 w9 := fun h => h4 h12_10 h11_9 h11_12.symm h10_11.symm h9_10.symm h.symm
  obtain ⟨w15, hw15T, hw15B, h12_15, hw15n⟩ := hstepA hw12T hw12A {w1, w3, w5, w7, w9, w11, w13, w14} (by
    let N12 := T.filter (R w12)
    have hN12 : ∀ x ∈ N12, G.Adj w12 x := fun x hx => (Finset.mem_filter.mp hx).2.1
    have hsub : N12 ∩ {w1, w3, w5, w7, w9, w11, w13, w14} ⊆
        (N12 ∩ {w5, w7, w14}) ∪ ((N12 ∩ {w1, w13}) ∪ {w3, w11}) := by
      intro u hu
      obtain ⟨huN, huF⟩ := Finset.mem_inter.mp hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at huF
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      rcases huF with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inr (Or.inl ⟨huN, Or.inl rfl⟩)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inl ⟨huN, Or.inl rfl⟩
      · exact Or.inl ⟨huN, Or.inr (Or.inl rfl)⟩
      · exact absurd (hN12 _ huN) h12n9
      · exact Or.inr (Or.inr (Or.inr rfl))
      · exact Or.inr (Or.inl ⟨huN, Or.inr rfl⟩)
      · exact Or.inl ⟨huN, Or.inr (Or.inr rfl)⟩
    have hc1 : (N12 ∩ {w5, w7, w14}).card ≤ 1 := star_inter_card_le_one h4 h12_6 hN12 (by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption)
    have hc2 : (N12 ∩ {w1, w13}).card ≤ 1 := star_inter_card_le_one h4 h12_0 hN12 (by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact h10.symm
      · exact h0_13)
    have hc3 : ({w3, w11} : Finset V).card ≤ 2 := Finset.card_le_two
    have hle := le_trans (Finset.card_le_card hsub)
      (le_trans (Finset.card_union_le _ _)
        (Nat.add_le_add_left (Finset.card_union_le _ _) _))
    change (N12 ∩ {w1, w3, w5, w7, w9, w11, w13, w14}).card < 5
    omega)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or, ← ne_eq] at hw15n
  obtain ⟨h15_1, h15_3, h15_5, h15_7, h15_9, h15_11, h15_13, h15_14⟩ := hw15n
  -- Package w : Fin 16 → V
  let w : Fin 16 → V := fun i =>
    match i.val with
    | 0 => w0 | 1 => w1 | 2 => w2 | 3 => w3
    | 4 => w4 | 5 => w5 | 6 => w6 | 7 => w7
    | 8 => w8 | 9 => w9 | 10 => w10 | 11 => w11
    | 12 => w12 | 13 => w13 | 14 => w14 | _ => w15
  have hw_memT : ∀ i : Fin 16, w i ∈ T := by
    intro ⟨k, hk⟩
    match k, hk with
    | 0, _ => exact hw0T | 1, _ => exact hw1T | 2, _ => exact hw2T | 3, _ => exact hw3T
    | 4, _ => exact hw4T | 5, _ => exact hw5T | 6, _ => exact hw6T | 7, _ => exact hw7T
    | 8, _ => exact hw8T | 9, _ => exact hw9T | 10, _ => exact hw10T | 11, _ => exact hw11T
    | 12, _ => exact hw12T | 13, _ => exact hw13T | 14, _ => exact hw14T | 15, _ => exact hw15T
    | _ + 16, h => omega
  have hndA : [w0, w2, w4, w6, w8, w10, w12].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true]
    exact ⟨⟨h02, h04, h06, h80.symm, h10_0.symm, h12_0.symm⟩,
           ⟨h24, h26, h82.symm, h10_2.symm, h12_2.symm⟩,
           ⟨h46, h84.symm, h10_4.symm, h12_4.symm⟩,
           ⟨h86.symm, h10_6.symm, h12_6.symm⟩,
           ⟨h10_8.symm, h12_8.symm⟩, h12_10.symm⟩
  have hndB : [w1, w3, w5, w7, w9, w11, w13, w14, w15].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true]
    exact ⟨⟨h13, h15, h17, h91.symm, h11_1.symm, h13_1.symm, h1_14, h15_1.symm⟩,
           ⟨h35, h37, h93.symm, h11_3.symm, h13_3.symm, h3_14, h15_3.symm⟩,
           ⟨h75.symm, h95.symm, h11_5.symm, h13_5.symm, h14_5.symm, h15_5.symm⟩,
           ⟨h97.symm, h11_7.symm, h13_7.symm, h14_7.symm, h15_7.symm⟩,
           ⟨h11_9.symm, h9_13, h9_14, h15_9.symm⟩,
           ⟨h11_13, h11_14, h15_11.symm⟩,
           ⟨h13_14, h15_13.symm⟩, h15_14.symm⟩
  let listA : List V := [w0, w2, w4, w6, w8, w10, w12]
  let listB : List V := [w1, w3, w5, w7, w9, w11, w13, w14, w15]
  have hndAB : (listA ++ listB).Nodup := by
    rw [List.nodup_append]
    refine ⟨hndA, hndB, ?_⟩
    intro x hxA y hyB hxy
    subst hxy
    have hxA' : x ∈ A := by
      simp only [listA, List.mem_cons, List.not_mem_nil, or_false] at hxA
      rcases hxA with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    have hxB' : x ∈ B := by
      simp only [listB, List.mem_cons, List.not_mem_nil, or_false] at hyB
      rcases hyB with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    exact Finset.disjoint_left.mp hdisj hxA' hxB'
  let pos16 : Fin 16 → Fin 16 := fun ⟨k, _⟩ =>
    match k with
    | 0 => 0 | 2 => 1 | 4 => 2 | 6 => 3 | 8 => 4 | 10 => 5 | 12 => 6
    | 1 => 7 | 3 => 8 | 5 => 9 | 7 => 10 | 9 => 11 | 11 => 12 | 13 => 13 | 14 => 14 | _ => 15
  have hpos_inj : Function.Injective pos16 := by decide
  have hlenAB : (listA ++ listB).length = 16 := rfl
  let pos : Fin 16 → Fin (listA ++ listB).length := fun i => Fin.cast hlenAB.symm (pos16 i)
  have hw_eq_get : ∀ i : Fin 16, w i = (listA ++ listB).get (pos i) := by
    intro ⟨k, hk⟩
    match k, hk with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _
    | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ => rfl
    | _ + 16, h => omega
  have hw_inj : Function.Injective w := by
    intro i j hij
    rw [hw_eq_get i, hw_eq_get j] at hij
    have hcast := (List.nodup_iff_injective_get.mp hndAB) hij
    exact hpos_inj (Fin.cast_injective hlenAB.symm hcast)
  exact ⟨w, hw_memT, hw_inj, h10.symm, h21.symm, h32.symm, h43.symm, h54.symm, h65.symm,
    h67, h78, h89, h9_10, h10_11, h11_12, h0_13, h6_14, h12_15⟩

/-! ### Step 2: The 11-Step Forbidden-Tree Contradiction in `L₄` -/

/-- Helper: build `NoC16` contradiction from a function `f : Fin 16 → V` with a layer assignment
`L : Fin 16 → ℕ` such that `f i ∈ layer G v₀ (L i)`, where injectivity only needs to be checked
within each layer! -/
private lemma noC16_of_layered [Fintype V] (h16 : NoC16 G) (v₀ : V)
    (f : Fin 16 → V) (L : Fin 16 → ℕ)
    (hmem : ∀ i : Fin 16, f i ∈ layer G v₀ (L i))
    (hsame : ∀ i j : Fin 16, L i = L j → f i = f j → i = j)
    (hadj : ∀ i : Fin 16, G.Adj (f i) (f ⟨(i.val + 1) % 16, Nat.mod_lt _ (by omega)⟩)) :
    False := by
  refine h16 f ?_ hadj
  intro i j hij
  by_cases hL : L i = L j
  · exact hsame i j hL hij
  · exact absurd hij (ne_of_mem_layer hL (hmem i) (hmem j))

/-- In `L₄`, any 8-step simple path `u 0 - u 1 - ... - u 8` forces `r4 (u 0) = r4 (u 8)` (else `C₁₆`). -/
private lemma eq_r4_of_path8 [Fintype V] (h16 : NoC16 G) {v₀ : V}
    (u : Fin 9 → V) (hmem : ∀ i : Fin 9, u i ∈ layer G v₀ 4) (hinj : Function.Injective u)
    (h01 : G.Adj (u 0) (u 1)) (h12 : G.Adj (u 1) (u 2)) (h23 : G.Adj (u 2) (u 3))
    (h34 : G.Adj (u 3) (u 4)) (h45 : G.Adj (u 4) (u 5)) (h56 : G.Adj (u 5) (u 6))
    (h67 : G.Adj (u 6) (u 7)) (h78 : G.Adj (u 7) (u 8)) :
    r4 G v₀ (u 0) = r4 G v₀ (u 8) := by
  by_contra hrne
  have hqne : q4 G v₀ (u 0) ≠ q4 G v₀ (u 8) := fun h => hrne (by simp only [r4, h])
  have hsne : s4 G v₀ (u 0) ≠ s4 G v₀ (u 8) := fun h => hqne (by simp only [q4, h])
  let f : Fin 16 → V := fun ⟨k, _⟩ =>
    match k with
    | 0 => v₀ | 1 => r4 G v₀ (u 0) | 2 => q4 G v₀ (u 0) | 3 => s4 G v₀ (u 0)
    | 4 => u 0 | 5 => u 1 | 6 => u 2 | 7 => u 3
    | 8 => u 4 | 9 => u 5 | 10 => u 6 | 11 => u 7
    | 12 => u 8 | 13 => s4 G v₀ (u 8) | 14 => q4 G v₀ (u 8) | _ => r4 G v₀ (u 8)
  let L : Fin 16 → ℕ := fun ⟨k, _⟩ =>
    match k with
    | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3
    | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 => 4
    | 13 => 3 | 14 => 2 | _ => 1
  refine noC16_of_layered h16 v₀ f L ?_ ?_ ?_
  · intro ⟨k, hk⟩
    match k, hk with
    | 0, _ => exact mem_layer_iff.mpr (by dsimp [f, L]; simp)
    | 1, _ => exact r4_mem (hmem 0) | 2, _ => exact q4_mem (hmem 0) | 3, _ => exact s4_mem (hmem 0)
    | 4, _ => exact hmem 0 | 5, _ => exact hmem 1 | 6, _ => exact hmem 2 | 7, _ => exact hmem 3
    | 8, _ => exact hmem 4 | 9, _ => exact hmem 5 | 10, _ => exact hmem 6 | 11, _ => exact hmem 7
    | 12, _ => exact hmem 8 | 13, _ => exact s4_mem (hmem 8)
    | 14, _ => exact q4_mem (hmem 8) | 15, _ => exact r4_mem (hmem 8)
    | _ + 16, h => omega
  · intro i j hL hij
    have hL0 : ∀ x : Fin 16, L x = 0 → x = 0 := by decide
    have hL1 : ∀ x : Fin 16, L x = 1 → x = 1 ∨ x = 15 := by decide
    have hL2 : ∀ x : Fin 16, L x = 2 → x = 2 ∨ x = 14 := by decide
    have hL3 : ∀ x : Fin 16, L x = 3 → x = 3 ∨ x = 13 := by decide
    have hL4 : ∀ x : Fin 16, L x = 4 → 4 ≤ x.val ∧ x.val ≤ 12 := by decide
    have hLrng : ∀ x : Fin 16, L x = 0 ∨ L x = 1 ∨ L x = 2 ∨ L x = 3 ∨ L x = 4 := by decide
    rcases hLrng i with hi0 | hi1 | hi2 | hi3 | hi4
    · rw [hL0 i hi0, hL0 j (hL.symm.trans hi0)]
    · rcases hL1 i hi1 with rfl | rfl <;> rcases hL1 j (hL.symm.trans hi1) with rfl | rfl
      · rfl
      · exact absurd hij hrne
      · exact absurd hij.symm hrne
      · rfl
    · rcases hL2 i hi2 with rfl | rfl <;> rcases hL2 j (hL.symm.trans hi2) with rfl | rfl
      · rfl
      · exact absurd hij hqne
      · exact absurd hij.symm hqne
      · rfl
    · rcases hL3 i hi3 with rfl | rfl <;> rcases hL3 j (hL.symm.trans hi3) with rfl | rfl
      · rfl
      · exact absurd hij hsne
      · exact absurd hij.symm hsne
      · rfl
    · have h4i := hL4 i hi4
      have h4j := hL4 j (hL.symm.trans hi4)
      have hf4 : ∀ x : Fin 16, (hx : 4 ≤ x.val ∧ x.val ≤ 12) → f x = u ⟨x.val - 4, by omega⟩ := by
        intro ⟨k, hk⟩ hx
        match k, hk, hx with
        | 4, _, _ | 5, _, _ | 6, _, _ | 7, _, _ | 8, _, _ | 9, _, _ | 10, _, _ | 11, _, _ | 12, _, _ => rfl
      rw [hf4 i h4i, hf4 j h4j] at hij
      have hEq := congrArg Fin.val (hinj hij)
      ext; dsimp at hEq; omega
  · intro ⟨k, hk⟩
    match k, hk with
    | 0, _ => exact mem_layer_one_iff.mp (r4_mem (hmem 0))
    | 1, _ => exact r4_adj_q4 (hmem 0)
    | 2, _ => exact q4_adj_s4 (hmem 0)
    | 3, _ => exact s4_adj (hmem 0)
    | 4, _ => exact h01 | 5, _ => exact h12 | 6, _ => exact h23 | 7, _ => exact h34
    | 8, _ => exact h45 | 9, _ => exact h56 | 10, _ => exact h67 | 11, _ => exact h78
    | 12, _ => exact (s4_adj (hmem 8)).symm
    | 13, _ => exact (q4_adj_s4 (hmem 8)).symm
    | 14, _ => exact (r4_adj_q4 (hmem 8)).symm
    | 15, _ => dsimp [f]; exact (mem_layer_one_iff.mp (r4_mem (hmem 8))).symm
    | _ + 16, h => omega

/-- In `L₄`, a 2-step simple path `a - b - c` forces `s4 a ≠ s4 c` (else `C₄`). -/
private lemma ne_s4_of_path2 [Fintype V] (h4 : NoC4 G) {v₀ a b c : V}
    (ha : a ∈ layer G v₀ 4) (hb : b ∈ layer G v₀ 4) (hc : c ∈ layer G v₀ 4)
    (hac : a ≠ c) (hab : G.Adj a b) (hbc : G.Adj b c) :
    s4 G v₀ a ≠ s4 G v₀ c := by
  intro heq
  have hsb : s4 G v₀ a ≠ b := ne_of_mem_layer (by omega) (s4_mem ha) hb
  have hsc : G.Adj (s4 G v₀ a) c := heq ▸ s4_adj hc
  exact h4 hsb hac (s4_adj ha) hab hbc hsc.symm

/-- In `L₄`, a 2-step simple path `a - b - c` with `r4 a = r4 c` forces `q4 a = q4 c` (else `C₈`). -/
private lemma eq_q4_of_path2_eq_r4 [Fintype V] (h8 : NoC8 G) {v₀ a b c : V}
    (ha : a ∈ layer G v₀ 4) (hb : b ∈ layer G v₀ 4) (hc : c ∈ layer G v₀ 4)
    (hab_ne : a ≠ b) (hac_ne : a ≠ c) (hbc_ne : b ≠ c)
    (hab : G.Adj a b) (hbc : G.Adj b c) (hreq : r4 G v₀ a = r4 G v₀ c) :
    q4 G v₀ a = q4 G v₀ c := by
  by_contra hqne
  have hsne : s4 G v₀ a ≠ s4 G v₀ c := fun h => hqne (by simp only [q4, h])
  have hra : r4 G v₀ a ∈ layer G v₀ 1 := r4_mem ha
  have hqa : q4 G v₀ a ∈ layer G v₀ 2 := q4_mem ha
  have hqc : q4 G v₀ c ∈ layer G v₀ 2 := q4_mem hc
  have hsa : s4 G v₀ a ∈ layer G v₀ 3 := s4_mem ha
  have hsc : s4 G v₀ c ∈ layer G v₀ 3 := s4_mem hc
  have hr_qc : G.Adj (r4 G v₀ a) (q4 G v₀ c) := hreq ▸ r4_adj_q4 hc
  have hnd8 : [r4 G v₀ a, q4 G v₀ a, s4 G v₀ a, a, b, c, s4 G v₀ c, q4 G v₀ c].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true]
    exact ⟨⟨ne_of_mem_layer (by omega) hra hqa, ne_of_mem_layer (by omega) hra hsa,
            ne_of_mem_layer (by omega) hra ha, ne_of_mem_layer (by omega) hra hb,
            ne_of_mem_layer (by omega) hra hc, ne_of_mem_layer (by omega) hra hsc,
            ne_of_mem_layer (by omega) hra hqc⟩,
           ⟨ne_of_mem_layer (by omega) hqa hsa, ne_of_mem_layer (by omega) hqa ha,
            ne_of_mem_layer (by omega) hqa hb, ne_of_mem_layer (by omega) hqa hc,
            ne_of_mem_layer (by omega) hqa hsc, hqne⟩,
           ⟨ne_of_mem_layer (by omega) hsa ha, ne_of_mem_layer (by omega) hsa hb,
            ne_of_mem_layer (by omega) hsa hc, hsne, ne_of_mem_layer (by omega) hsa hqc⟩,
           ⟨hab_ne, hac_ne, ne_of_mem_layer (by omega) ha hsc, ne_of_mem_layer (by omega) ha hqc⟩,
           ⟨hbc_ne, ne_of_mem_layer (by omega) hb hsc, ne_of_mem_layer (by omega) hb hqc⟩,
           ⟨ne_of_mem_layer (by omega) hc hsc, ne_of_mem_layer (by omega) hc hqc⟩,
           ne_of_mem_layer (by omega) hsc hqc⟩
  exact h8 hnd8 (r4_adj_q4 ha) (q4_adj_s4 ha) (s4_adj ha) hab hbc
    (s4_adj hc).symm (q4_adj_s4 hc).symm hr_qc.symm

/-- In `L₄`, a 4-step simple path `u0 - u1 - u2 - u3 - u4` with `q4 u0 = q4 u4` forces
`s4 u0 = s4 u4` (else `C₈`). -/
private lemma eq_s4_of_path4_eq_q4 [Fintype V] (h8 : NoC8 G) {v₀ u0 u1 u2 u3 u4 : V}
    (hu0 : u0 ∈ layer G v₀ 4) (hu1 : u1 ∈ layer G v₀ 4) (hu2 : u2 ∈ layer G v₀ 4)
    (hu3 : u3 ∈ layer G v₀ 4) (hu4 : u4 ∈ layer G v₀ 4)
    (hnd5 : [u0, u1, u2, u3, u4].Nodup)
    (h01 : G.Adj u0 u1) (h12 : G.Adj u1 u2) (h23 : G.Adj u2 u3) (h34 : G.Adj u3 u4)
    (hqeq : q4 G v₀ u0 = q4 G v₀ u4) :
    s4 G v₀ u0 = s4 G v₀ u4 := by
  by_contra hsne
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true, ← ne_eq] at hnd5
  rcases hnd5 with ⟨⟨h01n, h02n, h03n, h04n⟩, ⟨h12n, h13n, h14n⟩, ⟨h23n, h24n⟩, h34n⟩
  have hqu0 : q4 G v₀ u0 ∈ layer G v₀ 2 := q4_mem hu0
  have hsu0 : s4 G v₀ u0 ∈ layer G v₀ 3 := s4_mem hu0
  have hsu4 : s4 G v₀ u4 ∈ layer G v₀ 3 := s4_mem hu4
  have hq_s4 : G.Adj (q4 G v₀ u0) (s4 G v₀ u4) := hqeq ▸ q4_adj_s4 hu4
  have hnd8 : [q4 G v₀ u0, s4 G v₀ u0, u0, u1, u2, u3, u4, s4 G v₀ u4].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true]
    exact ⟨⟨ne_of_mem_layer (by omega) hqu0 hsu0, ne_of_mem_layer (by omega) hqu0 hu0,
            ne_of_mem_layer (by omega) hqu0 hu1, ne_of_mem_layer (by omega) hqu0 hu2,
            ne_of_mem_layer (by omega) hqu0 hu3, ne_of_mem_layer (by omega) hqu0 hu4,
            ne_of_mem_layer (by omega) hqu0 hsu4⟩,
           ⟨ne_of_mem_layer (by omega) hsu0 hu0, ne_of_mem_layer (by omega) hsu0 hu1,
            ne_of_mem_layer (by omega) hsu0 hu2, ne_of_mem_layer (by omega) hsu0 hu3,
            ne_of_mem_layer (by omega) hsu0 hu4, hsne⟩,
           ⟨h01n, h02n, h03n, h04n, ne_of_mem_layer (by omega) hu0 hsu4⟩,
           ⟨h12n, h13n, h14n, ne_of_mem_layer (by omega) hu1 hsu4⟩,
           ⟨h23n, h24n, ne_of_mem_layer (by omega) hu2 hsu4⟩,
           ⟨h34n, ne_of_mem_layer (by omega) hu3 hsu4⟩,
           ne_of_mem_layer (by omega) hu4 hsu4⟩
  exact h8 hnd8 (q4_adj_s4 hu0) (s4_adj hu0) h01 h12 h23 h34 (s4_adj hu4).symm hq_s4.symm

/-- Two-segment `C₁₆` helper (`6 + 4 + 4 + 2 = 16`): given 8 distinct vertices `u : Fin 8 → V` in `L₄`
forming two disjoint paths `u 0 - u 1 - u 2 - u 3 - u 4` and `u 5 - u 6 - u 7` with
`r4 (u 0) = r4 (u 7)`, `q4 (u 4) = q4 (u 5)`, `s4 (u 4) ≠ s4 (u 5)`, and `r4 (u 0) ≠ r4 (u 4)`,
we must have `q4 (u 0) = q4 (u 7)`. -/
private lemma eq_q4_of_two_seg_6_4 [Fintype V] (h16 : NoC16 G) {v₀ : V}
    (u : Fin 8 → V) (hmem : ∀ i : Fin 8, u i ∈ layer G v₀ 4) (hinj : Function.Injective u)
    (h01 : G.Adj (u 0) (u 1)) (h12 : G.Adj (u 1) (u 2)) (h23 : G.Adj (u 2) (u 3))
    (h34 : G.Adj (u 3) (u 4)) (h56 : G.Adj (u 5) (u 6)) (h67 : G.Adj (u 6) (u 7))
    (hr07 : r4 G v₀ (u 0) = r4 G v₀ (u 7)) (hq45 : q4 G v₀ (u 4) = q4 G v₀ (u 5))
    (hs45 : s4 G v₀ (u 4) ≠ s4 G v₀ (u 5)) (hr04 : r4 G v₀ (u 0) ≠ r4 G v₀ (u 4)) :
    q4 G v₀ (u 0) = q4 G v₀ (u 7) := by
  by_contra hq07
  have hs07 : s4 G v₀ (u 0) ≠ s4 G v₀ (u 7) := fun h => hq07 (by simp only [q4, h])
  have hq04 : q4 G v₀ (u 0) ≠ q4 G v₀ (u 4) := fun h => hr04 (by simp only [r4, h])
  have hq74 : q4 G v₀ (u 7) ≠ q4 G v₀ (u 4) := fun h => hr04 (by rw [hr07]; simp only [r4, h])
  have hs04 : s4 G v₀ (u 0) ≠ s4 G v₀ (u 4) := fun h => hq04 (by simp only [q4, h])
  have hs05 : s4 G v₀ (u 0) ≠ s4 G v₀ (u 5) := fun h => hq04 (by rw [hq45]; simp only [q4, h])
  have hs74 : s4 G v₀ (u 7) ≠ s4 G v₀ (u 4) := fun h => hq74 (by simp only [q4, h])
  have hs75 : s4 G v₀ (u 7) ≠ s4 G v₀ (u 5) := fun h => hq74 (by rw [hq45]; simp only [q4, h])
  let f : Fin 16 → V := fun ⟨k, _⟩ =>
    match k with
    | 0 => r4 G v₀ (u 0) | 1 => q4 G v₀ (u 0) | 2 => s4 G v₀ (u 0)
    | 3 => u 0 | 4 => u 1 | 5 => u 2 | 6 => u 3 | 7 => u 4
    | 8 => s4 G v₀ (u 4) | 9 => q4 G v₀ (u 4) | 10 => s4 G v₀ (u 5)
    | 11 => u 5 | 12 => u 6 | 13 => u 7
    | 14 => s4 G v₀ (u 7) | _ => q4 G v₀ (u 7)
  let L : Fin 16 → ℕ := fun ⟨k, _⟩ =>
    match k with
    | 0 => 1 | 1 | 9 | 15 => 2 | 2 | 8 | 10 | 14 => 3
    | _ => 4
  refine noC16_of_layered h16 v₀ f L ?_ ?_ ?_
  · intro ⟨k, hk⟩
    match k, hk with
    | 0, _ => exact r4_mem (hmem 0) | 1, _ => exact q4_mem (hmem 0) | 2, _ => exact s4_mem (hmem 0)
    | 3, _ => exact hmem 0 | 4, _ => exact hmem 1 | 5, _ => exact hmem 2 | 6, _ => exact hmem 3
    | 7, _ => exact hmem 4 | 8, _ => exact s4_mem (hmem 4) | 9, _ => exact q4_mem (hmem 4)
    | 10, _ => exact s4_mem (hmem 5) | 11, _ => exact hmem 5 | 12, _ => exact hmem 6
    | 13, _ => exact hmem 7 | 14, _ => exact s4_mem (hmem 7) | 15, _ => exact q4_mem (hmem 7)
    | _ + 16, h => omega
  · intro i j hL hij
    have hL1 : ∀ x : Fin 16, L x = 1 → x = 0 := by decide
    have hL2 : ∀ x : Fin 16, L x = 2 → x = 1 ∨ x = 9 ∨ x = 15 := by decide
    have hL3 : ∀ x : Fin 16, L x = 3 → x = 2 ∨ x = 8 ∨ x = 10 ∨ x = 14 := by decide
    let map4 : Fin 16 → Fin 8 := fun ⟨k, _⟩ =>
      match k with | 3 => 0 | 4 => 1 | 5 => 2 | 6 => 3 | 7 => 4 | 11 => 5 | 12 => 6 | _ => 7
    have hmap4_inj : ∀ x y : Fin 16, L x = 4 → L y = 4 → map4 x = map4 y → x = y := by decide
    have hf4 : ∀ x : Fin 16, L x = 4 → f x = u (map4 x) := by
      intro ⟨k, hk⟩ hLx
      match k, hk with
      | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 11, _ | 12, _ | 13, _ => rfl
      | 0, _ | 1, _ | 2, _ | 8, _ | 9, _ | 10, _ | 14, _ | 15, _ => simp [L] at hLx
      | _ + 16, h => omega
    have hLrng : ∀ x : Fin 16, L x = 1 ∨ L x = 2 ∨ L x = 3 ∨ L x = 4 := by decide
    rcases hLrng i with hi1 | hi2 | hi3 | hi4
    · rw [hL1 i hi1, hL1 j (hL.symm.trans hi1)]
    · rcases hL2 i hi2 with rfl | rfl | rfl <;> rcases hL2 j (hL.symm.trans hi2) with rfl | rfl | rfl
      · rfl
      · exact absurd hij hq04
      · exact absurd hij hq07
      · exact absurd hij.symm hq04
      · rfl
      · exact absurd hij.symm hq74
      · exact absurd hij.symm hq07
      · exact absurd hij hq74
      · rfl
    · rcases hL3 i hi3 with rfl | rfl | rfl | rfl <;> rcases hL3 j (hL.symm.trans hi3) with rfl | rfl | rfl | rfl
      · rfl
      · exact absurd hij hs04
      · exact absurd hij hs05
      · exact absurd hij hs07
      · exact absurd hij.symm hs04
      · rfl
      · exact absurd hij hs45
      · exact absurd hij.symm hs74
      · exact absurd hij.symm hs05
      · exact absurd hij.symm hs45
      · rfl
      · exact absurd hij.symm hs75
      · exact absurd hij.symm hs07
      · exact absurd hij hs74
      · exact absurd hij hs75
      · rfl
    · have hj4 : L j = 4 := hL.symm.trans hi4
      rw [hf4 i hi4, hf4 j hj4] at hij
      exact hmap4_inj i j hi4 hj4 (hinj hij)
  · intro ⟨k, hk⟩
    match k, hk with
    | 0, _ => exact r4_adj_q4 (hmem 0) | 1, _ => exact q4_adj_s4 (hmem 0)
    | 2, _ => exact s4_adj (hmem 0) | 3, _ => exact h01 | 4, _ => exact h12
    | 5, _ => exact h23 | 6, _ => exact h34 | 7, _ => exact (s4_adj (hmem 4)).symm
    | 8, _ => exact (q4_adj_s4 (hmem 4)).symm
    | 9, _ => dsimp [f]; rw [hq45]; exact q4_adj_s4 (hmem 5)
    | 10, _ => exact s4_adj (hmem 5) | 11, _ => exact h56 | 12, _ => exact h67
    | 13, _ => exact (s4_adj (hmem 7)).symm | 14, _ => exact (q4_adj_s4 (hmem 7)).symm
    | 15, _ => dsimp [f]; rw [hr07]; exact (r4_adj_q4 (hmem 7)).symm
    | _ + 16, h => omega

/-- Two-segment `C₁₆` helper (`4 + 4 + 4 + 4 = 16`): given 10 distinct vertices `u : Fin 10 → V` in `L₄`
forming two disjoint 4-step paths `u 0..u 4` and `u 5..u 9` with `q4 (u 0) = q4 (u 9)`,
`q4 (u 4) = q4 (u 5)`, `s4 (u 4) ≠ s4 (u 5)`, and `q4 (u 0) ≠ q4 (u 4)`, we must have
`s4 (u 0) = s4 (u 9)`. -/
private lemma eq_s4_of_two_seg_4_4 [Fintype V] (h16 : NoC16 G) {v₀ : V}
    (u : Fin 10 → V) (hmem : ∀ i : Fin 10, u i ∈ layer G v₀ 4) (hinj : Function.Injective u)
    (h01 : G.Adj (u 0) (u 1)) (h12 : G.Adj (u 1) (u 2)) (h23 : G.Adj (u 2) (u 3))
    (h34 : G.Adj (u 3) (u 4)) (h56 : G.Adj (u 5) (u 6)) (h67 : G.Adj (u 6) (u 7))
    (h78 : G.Adj (u 7) (u 8)) (h89 : G.Adj (u 8) (u 9))
    (hq09 : q4 G v₀ (u 0) = q4 G v₀ (u 9)) (hq45 : q4 G v₀ (u 4) = q4 G v₀ (u 5))
    (hs45 : s4 G v₀ (u 4) ≠ s4 G v₀ (u 5)) (hq04 : q4 G v₀ (u 0) ≠ q4 G v₀ (u 4)) :
    s4 G v₀ (u 0) = s4 G v₀ (u 9) := by
  by_contra hs09
  have hs04 : s4 G v₀ (u 0) ≠ s4 G v₀ (u 4) := fun h => hq04 (by simp only [q4, h])
  have hs05 : s4 G v₀ (u 0) ≠ s4 G v₀ (u 5) := fun h => hq04 (by rw [hq45]; simp only [q4, h])
  have hs94 : s4 G v₀ (u 9) ≠ s4 G v₀ (u 4) := fun h => hq04 (by rw [hq09]; simp only [q4, h])
  have hs95 : s4 G v₀ (u 9) ≠ s4 G v₀ (u 5) := fun h => hq04 (by rw [hq09, hq45]; simp only [q4, h])
  let f : Fin 16 → V := fun ⟨k, _⟩ =>
    match k with
    | 0 => q4 G v₀ (u 0) | 1 => s4 G v₀ (u 0)
    | 2 => u 0 | 3 => u 1 | 4 => u 2 | 5 => u 3 | 6 => u 4
    | 7 => s4 G v₀ (u 4) | 8 => q4 G v₀ (u 4) | 9 => s4 G v₀ (u 5)
    | 10 => u 5 | 11 => u 6 | 12 => u 7 | 13 => u 8 | 14 => u 9
    | _ => s4 G v₀ (u 9)
  let L : Fin 16 → ℕ := fun ⟨k, _⟩ =>
    match k with
    | 0 | 8 => 2 | 1 | 7 | 9 | 15 => 3
    | _ => 4
  refine noC16_of_layered h16 v₀ f L ?_ ?_ ?_
  · intro ⟨k, hk⟩
    match k, hk with
    | 0, _ => exact q4_mem (hmem 0) | 1, _ => exact s4_mem (hmem 0)
    | 2, _ => exact hmem 0 | 3, _ => exact hmem 1 | 4, _ => exact hmem 2 | 5, _ => exact hmem 3
    | 6, _ => exact hmem 4 | 7, _ => exact s4_mem (hmem 4) | 8, _ => exact q4_mem (hmem 4)
    | 9, _ => exact s4_mem (hmem 5) | 10, _ => exact hmem 5 | 11, _ => exact hmem 6
    | 12, _ => exact hmem 7 | 13, _ => exact hmem 8 | 14, _ => exact hmem 9
    | 15, _ => exact s4_mem (hmem 9)
    | _ + 16, h => omega
  · intro i j hL hij
    have hL2 : ∀ x : Fin 16, L x = 2 → x = 0 ∨ x = 8 := by decide
    have hL3 : ∀ x : Fin 16, L x = 3 → x = 1 ∨ x = 7 ∨ x = 9 ∨ x = 15 := by decide
    let map4 : Fin 16 → Fin 10 := fun ⟨k, _⟩ =>
      match k with | 2 => 0 | 3 => 1 | 4 => 2 | 5 => 3 | 6 => 4 | 10 => 5 | 11 => 6 | 12 => 7 | 13 => 8 | _ => 9
    have hmap4_inj : ∀ x y : Fin 16, L x = 4 → L y = 4 → map4 x = map4 y → x = y := by decide
    have hf4 : ∀ x : Fin 16, L x = 4 → f x = u (map4 x) := by
      intro ⟨k, hk⟩ hLx
      match k, hk with
      | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ => rfl
      | 0, _ | 1, _ | 7, _ | 8, _ | 9, _ | 15, _ => simp [L] at hLx
      | _ + 16, h => omega
    have hLrng : ∀ x : Fin 16, L x = 2 ∨ L x = 3 ∨ L x = 4 := by decide
    rcases hLrng i with hi2 | hi3 | hi4
    · rcases hL2 i hi2 with rfl | rfl <;> rcases hL2 j (hL.symm.trans hi2) with rfl | rfl
      · rfl
      · exact absurd hij hq04
      · exact absurd hij.symm hq04
      · rfl
    · rcases hL3 i hi3 with rfl | rfl | rfl | rfl <;> rcases hL3 j (hL.symm.trans hi3) with rfl | rfl | rfl | rfl
      · rfl
      · exact absurd hij hs04
      · exact absurd hij hs05
      · exact absurd hij hs09
      · exact absurd hij.symm hs04
      · rfl
      · exact absurd hij hs45
      · exact absurd hij.symm hs94
      · exact absurd hij.symm hs05
      · exact absurd hij.symm hs45
      · rfl
      · exact absurd hij.symm hs95
      · exact absurd hij.symm hs09
      · exact absurd hij hs94
      · exact absurd hij hs95
      · rfl
    · have hj4 : L j = 4 := hL.symm.trans hi4
      rw [hf4 i hi4, hf4 j hj4] at hij
      exact hmap4_inj i j hi4 hj4 (hinj hij)
  · intro ⟨k, hk⟩
    match k, hk with
    | 0, _ => exact q4_adj_s4 (hmem 0) | 1, _ => exact s4_adj (hmem 0)
    | 2, _ => exact h01 | 3, _ => exact h12 | 4, _ => exact h23 | 5, _ => exact h34
    | 6, _ => exact (s4_adj (hmem 4)).symm | 7, _ => exact (q4_adj_s4 (hmem 4)).symm
    | 8, _ => dsimp [f]; rw [hq45]; exact q4_adj_s4 (hmem 5)
    | 9, _ => exact s4_adj (hmem 5)
    | 10, _ => exact h56 | 11, _ => exact h67 | 12, _ => exact h78 | 13, _ => exact h89
    | 14, _ => exact (s4_adj (hmem 9)).symm
    | 15, _ => dsimp [f]; rw [hq09]; exact (q4_adj_s4 (hmem 9)).symm
    | _ + 16, h => omega

/--
Main Layer-4 Forbidden-Tree Contradiction: no embedding of `Path₁₂ + teeth(0, 6, 12)` into `L₄`
can exist under `NoC4 G`, `NoC8 G`, and `NoC16 G`.
-/
theorem no_tree16_in_L4 [Fintype V] (h4 : NoC4 G) (h8 : NoC8 G) (h16 : NoC16 G) {v₀ : V}
    (w : Fin 16 → V) (hmem : ∀ i : Fin 16, w i ∈ layer G v₀ 4) (hinj : Function.Injective w)
    (h01 : G.Adj (w 0) (w 1)) (h12 : G.Adj (w 1) (w 2)) (h23 : G.Adj (w 2) (w 3))
    (h34 : G.Adj (w 3) (w 4)) (h45 : G.Adj (w 4) (w 5)) (h56 : G.Adj (w 5) (w 6))
    (h67 : G.Adj (w 6) (w 7)) (h78 : G.Adj (w 7) (w 8)) (h89 : G.Adj (w 8) (w 9))
    (h9_10 : G.Adj (w 9) (w 10)) (h10_11 : G.Adj (w 10) (w 11)) (h11_12 : G.Adj (w 11) (w 12))
    (h0_13 : G.Adj (w 0) (w 13)) (h6_14 : G.Adj (w 6) (w 14)) (h12_15 : G.Adj (w 12) (w 15)) :
    False := by
  have hne : ∀ {i j : Fin 16}, i ≠ j → w i ≠ w j := fun h => hinj.ne h
  -- Step 1: Six 8-step paths force r4 equalities!
  have hpath8 : ∀ (idx : Fin 9 → Fin 16), Function.Injective idx →
      G.Adj (w (idx 0)) (w (idx 1)) → G.Adj (w (idx 1)) (w (idx 2)) →
      G.Adj (w (idx 2)) (w (idx 3)) → G.Adj (w (idx 3)) (w (idx 4)) →
      G.Adj (w (idx 4)) (w (idx 5)) → G.Adj (w (idx 5)) (w (idx 6)) →
      G.Adj (w (idx 6)) (w (idx 7)) → G.Adj (w (idx 7)) (w (idx 8)) →
      r4 G v₀ (w (idx 0)) = r4 G v₀ (w (idx 8)) :=
    fun idx hidx e0 e1 e2 e3 e4 e5 e6 e7 =>
      eq_r4_of_path8 h16 (fun i => w (idx i)) (fun i => hmem (idx i)) (hinj.comp hidx)
        e0 e1 e2 e3 e4 e5 e6 e7
  have hr13_7 : r4 G v₀ (w 13) = r4 G v₀ (w 7) :=
    hpath8 (fun ⟨k, _⟩ => match k with | 0 => 13 | 1 => 0 | 2 => 1 | 3 => 2 | 4 => 3 | 5 => 4 | 6 => 5 | 7 => 6 | _ => 7)
      (by decide) h0_13.symm h01 h12 h23 h34 h45 h56 h67
  have hr13_14 : r4 G v₀ (w 13) = r4 G v₀ (w 14) :=
    hpath8 (fun ⟨k, _⟩ => match k with | 0 => 13 | 1 => 0 | 2 => 1 | 3 => 2 | 4 => 3 | 5 => 4 | 6 => 5 | 7 => 6 | _ => 14)
      (by decide) h0_13.symm h01 h12 h23 h34 h45 h56 h6_14
  have hr14_15 : r4 G v₀ (w 14) = r4 G v₀ (w 15) :=
    hpath8 (fun ⟨k, _⟩ => match k with | 0 => 14 | 1 => 6 | 2 => 7 | 3 => 8 | 4 => 9 | 5 => 10 | 6 => 11 | 7 => 12 | _ => 15)
      (by decide) h6_14.symm h67 h78 h89 h9_10 h10_11 h11_12 h12_15
  have hr5_15 : r4 G v₀ (w 5) = r4 G v₀ (w 15) :=
    hpath8 (fun ⟨k, _⟩ => match k with | 0 => 5 | 1 => 6 | 2 => 7 | 3 => 8 | 4 => 9 | 5 => 10 | 6 => 11 | 7 => 12 | _ => 15)
      (by decide) h56 h67 h78 h89 h9_10 h10_11 h11_12 h12_15
  have hr1_9 : r4 G v₀ (w 1) = r4 G v₀ (w 9) :=
    hpath8 (fun ⟨k, _⟩ => match k with | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 4 | 4 => 5 | 5 => 6 | 6 => 7 | 7 => 8 | _ => 9)
      (by decide) h12 h23 h34 h45 h56 h67 h78 h89
  have hr3_11 : r4 G v₀ (w 3) = r4 G v₀ (w 11) :=
    hpath8 (fun ⟨k, _⟩ => match k with | 0 => 3 | 1 => 4 | 2 => 5 | 3 => 6 | 4 => 7 | 5 => 8 | 6 => 9 | 7 => 10 | _ => 11)
      (by decide) h34 h45 h56 h67 h78 h89 h9_10 h10_11
  have hr5_7 : r4 G v₀ (w 5) = r4 G v₀ (w 7) :=
    hr5_15.trans (hr14_15.symm.trans (hr13_14.symm.trans hr13_7))
  have hr5_14 : r4 G v₀ (w 5) = r4 G v₀ (w 14) := hr5_15.trans hr14_15.symm
  have hr7_14 : r4 G v₀ (w 7) = r4 G v₀ (w 14) := hr5_7.symm.trans hr5_14
  -- Step 2: w5, w7, w14 share q4 and have pairwise distinct s4!
  have hq5_7 : q4 G v₀ (w 5) = q4 G v₀ (w 7) :=
    eq_q4_of_path2_eq_r4 h8 (hmem 5) (hmem 6) (hmem 7)
      (hne (by decide)) (hne (by decide)) (hne (by decide)) h56 h67 hr5_7
  have hq5_14 : q4 G v₀ (w 5) = q4 G v₀ (w 14) :=
    eq_q4_of_path2_eq_r4 h8 (hmem 5) (hmem 6) (hmem 14)
      (hne (by decide)) (hne (by decide)) (hne (by decide)) h56 h6_14 hr5_14
  have hq7_14 : q4 G v₀ (w 7) = q4 G v₀ (w 14) := hq5_7.symm.trans hq5_14
  have hs5_7 : s4 G v₀ (w 5) ≠ s4 G v₀ (w 7) :=
    ne_s4_of_path2 h4 (hmem 5) (hmem 6) (hmem 7) (hne (by decide)) h56 h67
  have hs5_14 : s4 G v₀ (w 5) ≠ s4 G v₀ (w 14) :=
    ne_s4_of_path2 h4 (hmem 5) (hmem 6) (hmem 14) (hne (by decide)) h56 h6_14
  have hs7_14 : s4 G v₀ (w 7) ≠ s4 G v₀ (w 14) :=
    ne_s4_of_path2 h4 (hmem 7) (hmem 6) (hmem 14) (hne (by decide)) h67.symm h6_14
  -- Step 3: r4 (w 9) ≠ r4 (w 5) and r4 (w 3) ≠ r4 (w 5)!
  have hr9_ne : r4 G v₀ (w 9) ≠ r4 G v₀ (w 5) := by
    intro hr95
    have hq79 : q4 G v₀ (w 7) = q4 G v₀ (w 9) :=
      eq_q4_of_path2_eq_r4 h8 (hmem 7) (hmem 8) (hmem 9)
        (hne (by decide)) (hne (by decide)) (hne (by decide)) h78 h89 (hr5_7.symm.trans hr95.symm)
    have hs95 : s4 G v₀ (w 9) = s4 G v₀ (w 5) :=
      eq_s4_of_path4_eq_q4 h8 (hmem 9) (hmem 8) (hmem 7) (hmem 6) (hmem 5) (by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          List.nodup_nil, not_false_eq_true, and_true]
        exact ⟨⟨hne (by decide), hne (by decide), hne (by decide), hne (by decide)⟩,
               ⟨hne (by decide), hne (by decide), hne (by decide)⟩,
               ⟨hne (by decide), hne (by decide)⟩, hne (by decide)⟩)
        h89.symm h78.symm h67.symm h56.symm (hq79.symm.trans hq5_7.symm)
    have hs9_14 : s4 G v₀ (w 9) = s4 G v₀ (w 14) :=
      eq_s4_of_path4_eq_q4 h8 (hmem 9) (hmem 8) (hmem 7) (hmem 6) (hmem 14) (by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          List.nodup_nil, not_false_eq_true, and_true]
        exact ⟨⟨hne (by decide), hne (by decide), hne (by decide), hne (by decide)⟩,
               ⟨hne (by decide), hne (by decide), hne (by decide)⟩,
               ⟨hne (by decide), hne (by decide)⟩, hne (by decide)⟩)
        h89.symm h78.symm h67.symm h6_14 (hq79.symm.trans hq7_14)
    exact hs5_14 (hs95.symm.trans hs9_14)
  have hr3_ne : r4 G v₀ (w 3) ≠ r4 G v₀ (w 5) := by
    intro hr35
    have hq35 : q4 G v₀ (w 3) = q4 G v₀ (w 5) :=
      eq_q4_of_path2_eq_r4 h8 (hmem 3) (hmem 4) (hmem 5)
        (hne (by decide)) (hne (by decide)) (hne (by decide)) h34 h45 hr35
    have hs37 : s4 G v₀ (w 3) = s4 G v₀ (w 7) :=
      eq_s4_of_path4_eq_q4 h8 (hmem 3) (hmem 4) (hmem 5) (hmem 6) (hmem 7) (by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          List.nodup_nil, not_false_eq_true, and_true]
        exact ⟨⟨hne (by decide), hne (by decide), hne (by decide), hne (by decide)⟩,
               ⟨hne (by decide), hne (by decide), hne (by decide)⟩,
               ⟨hne (by decide), hne (by decide)⟩, hne (by decide)⟩)
        h34 h45 h56 h67 (hq35.trans hq5_7)
    have hs3_14 : s4 G v₀ (w 3) = s4 G v₀ (w 14) :=
      eq_s4_of_path4_eq_q4 h8 (hmem 3) (hmem 4) (hmem 5) (hmem 6) (hmem 14) (by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          List.nodup_nil, not_false_eq_true, and_true]
        exact ⟨⟨hne (by decide), hne (by decide), hne (by decide), hne (by decide)⟩,
               ⟨hne (by decide), hne (by decide), hne (by decide)⟩,
               ⟨hne (by decide), hne (by decide)⟩, hne (by decide)⟩)
        h34 h45 h56 h6_14 (hq35.trans hq5_14)
    exact hs7_14 (hs37.symm.trans hs3_14)
  have hr1_ne5 : r4 G v₀ (w 1) ≠ r4 G v₀ (w 5) := hr1_9.symm ▸ hr9_ne
  have hr11_ne7 : r4 G v₀ (w 11) ≠ r4 G v₀ (w 7) := by
    rw [← hr3_11, ← hr5_7]; exact hr3_ne
  -- Step 4: Two-segment C₁₆ forces q4 (w 1) = q4 (w 9) and q4 (w 11) = q4 (w 3)!
  have hq1_9 : q4 G v₀ (w 1) = q4 G v₀ (w 9) :=
    eq_q4_of_two_seg_6_4 h16
      (fun ⟨k, _⟩ => w (match k with | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 4 | 4 => 5 | 5 => 7 | 6 => 8 | _ => 9))
      (fun ⟨k, _⟩ => hmem _)
      (hinj.comp (by decide))
      h12 h23 h34 h45 h78 h89 hr1_9 hq5_7 hs5_7 hr1_ne5
  have hq11_3 : q4 G v₀ (w 11) = q4 G v₀ (w 3) :=
    eq_q4_of_two_seg_6_4 h16
      (fun ⟨k, _⟩ => w (match k with | 0 => 11 | 1 => 10 | 2 => 9 | 3 => 8 | 4 => 7 | 5 => 5 | 6 => 4 | _ => 3))
      (fun ⟨k, _⟩ => hmem _)
      (hinj.comp (by decide))
      h10_11.symm h9_10.symm h89.symm h78.symm h45.symm h34.symm
      hr3_11.symm hq5_7.symm hs5_7.symm hr11_ne7
  -- Step 5: Two-segment C₁₆ forces s4 (w 1) = s4 (w 9) and s4 (w 3) = s4 (w 11)!
  have hq1_ne5 : q4 G v₀ (w 1) ≠ q4 G v₀ (w 5) := fun h => hr1_ne5 (by simp only [r4, h])
  have hq3_ne14 : q4 G v₀ (w 3) ≠ q4 G v₀ (w 14) := fun h =>
    hr3_ne (by rw [hr5_14]; simp only [r4, h])
  have hs1_9 : s4 G v₀ (w 1) = s4 G v₀ (w 9) :=
    eq_s4_of_two_seg_4_4 h16
      (fun ⟨k, _⟩ => w (match k with | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 4 | 4 => 5 | 5 => 14 | 6 => 6 | 7 => 7 | 8 => 8 | _ => 9))
      (fun ⟨k, _⟩ => hmem _)
      (hinj.comp (by decide))
      h12 h23 h34 h45 h6_14.symm h67 h78 h89 hq1_9 hq5_14 hs5_14 hq1_ne5
  have hs3_11 : s4 G v₀ (w 3) = s4 G v₀ (w 11) :=
    eq_s4_of_two_seg_4_4 h16
      (fun ⟨k, _⟩ => w (match k with | 0 => 3 | 1 => 4 | 2 => 5 | 3 => 6 | 4 => 14 | 5 => 7 | 6 => 8 | 7 => 9 | 8 => 10 | _ => 11))
      (fun ⟨k, _⟩ => hmem _)
      (hinj.comp (by decide))
      h34 h45 h56 h6_14 h78 h89 h9_10 h10_11 hq11_3.symm hq7_14.symm hs7_14.symm hq3_ne14
  -- Step 6: Finale! s4 (w 1) ≠ s4 (w 3) (NoC4 on w1-w2-w3) gives C₈ [s1, w1, w2, w3, s3, w11, w10, w9]!
  have hs1_3 : s4 G v₀ (w 1) ≠ s4 G v₀ (w 3) :=
    ne_s4_of_path2 h4 (hmem 1) (hmem 2) (hmem 3) (hne (by decide)) h12 h23
  have hs1_mem : s4 G v₀ (w 1) ∈ layer G v₀ 3 := s4_mem (hmem 1)
  have hs3_mem : s4 G v₀ (w 3) ∈ layer G v₀ 3 := s4_mem (hmem 3)
  have hs1_w9 : G.Adj (s4 G v₀ (w 1)) (w 9) := hs1_9 ▸ s4_adj (hmem 9)
  have hs3_w11 : G.Adj (s4 G v₀ (w 3)) (w 11) := hs3_11 ▸ s4_adj (hmem 11)
  have hnd8 : [s4 G v₀ (w 1), w 1, w 2, w 3, s4 G v₀ (w 3), w 11, w 10, w 9].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true]
    exact ⟨⟨ne_of_mem_layer (by omega) hs1_mem (hmem 1), ne_of_mem_layer (by omega) hs1_mem (hmem 2),
            ne_of_mem_layer (by omega) hs1_mem (hmem 3), hs1_3,
            ne_of_mem_layer (by omega) hs1_mem (hmem 11), ne_of_mem_layer (by omega) hs1_mem (hmem 10),
            ne_of_mem_layer (by omega) hs1_mem (hmem 9)⟩,
           ⟨hne (by decide), hne (by decide), ne_of_mem_layer (by omega) (hmem 1) hs3_mem,
            hne (by decide), hne (by decide), hne (by decide)⟩,
           ⟨hne (by decide), ne_of_mem_layer (by omega) (hmem 2) hs3_mem,
            hne (by decide), hne (by decide), hne (by decide)⟩,
           ⟨ne_of_mem_layer (by omega) (hmem 3) hs3_mem,
            hne (by decide), hne (by decide), hne (by decide)⟩,
           ⟨ne_of_mem_layer (by omega) hs3_mem (hmem 11), ne_of_mem_layer (by omega) hs3_mem (hmem 10),
            ne_of_mem_layer (by omega) hs3_mem (hmem 9)⟩,
           ⟨hne (by decide), hne (by decide)⟩, hne (by decide)⟩
  exact h8 hnd8 (s4_adj (hmem 1)) h12 h23 (s4_adj (hmem 3)).symm hs3_w11 h10_11.symm h9_10.symm hs1_w9.symm

/-! ### Step 3: Combining Max-Cut + 4-Degeneracy to Bound `G[L₄]` -/

/-- Under `NoC4 G`, `NoC8 G`, and `NoC16 G`, the internal degree sum in `L₄` is at most `16 * |L₄|`. -/
theorem sum_deg_L4_le [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (h4 : NoC4 G) (h8 : NoC8 G) (h16 : NoC16 G) (v₀ : V) :
    ∑ v ∈ layer G v₀ 4, ((layer G v₀ 4).filter (G.Adj v)).card ≤ 16 * (layer G v₀ 4).card := by
  let L4 := layer G v₀ 4
  obtain ⟨A, hAsub, hcut⟩ := exists_max_cut_bipartition (G.Adj)
    (fun _ _ hab => hab.symm) (fun u => G.loopless.irrefl u) L4
  let B := L4 \ A
  have hdisj : Disjoint A B := Finset.disjoint_sdiff
  have hunion : A ∪ B = L4 := Finset.union_sdiff_of_subset hAsub
  let R (u v : V) : Prop := G.Adj u v ∧ ((u ∈ A ∧ v ∉ A) ∨ (u ∉ A ∧ v ∈ A))
  let Rbip (u v : V) : Prop := G.Adj u v ∧ ((u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A))
  have hR_eq : ∀ u ∈ L4, ∀ v ∈ L4, R u v ↔ Rbip u v := by
    intro u hu v hv
    simp only [R, Rbip, B, Finset.mem_sdiff, hu, hv, true_and]
  have hcut_deg : ∑ v ∈ L4, (L4.filter (R v)).card ≤ 8 * L4.card := by
    have h := sum_deg_le_of_degenerate R
      (fun _ _ ⟨hab, hs⟩ => ⟨hab.symm, by tauto⟩)
      (fun u ⟨huu, _⟩ => G.loopless.irrefl u huu)
      4 L4 (by
        intro T hTsub hTne
        by_contra hno
        push Not at hno
        have hmin_bip : ∀ v ∈ T, 5 ≤ (T.filter (Rbip v)).card := by
          intro v hvT
          have h5 : 5 ≤ (T.filter (R v)).card := hno v hvT
          have hfeq : T.filter (R v) = T.filter (Rbip v) := by
            ext u
            simp only [Finset.mem_filter]
            constructor
            · rintro ⟨huT, hvu⟩; exact ⟨huT, (hR_eq v (hTsub hvT) u (hTsub huT)).mp hvu⟩
            · rintro ⟨huT, hvu⟩; exact ⟨huT, (hR_eq v (hTsub hvT) u (hTsub huT)).mpr hvu⟩
          rw [← hfeq]; exact h5
        obtain ⟨w, hwT, hwinj, e01, e12, e23, e34, e45, e56, e67, e78, e89, e9_10, e10_11, e11_12,
          e0_13, e6_14, e12_15⟩ :=
          exists_tree16_of_noC4_bip_minDeg_ge_five h4 hdisj (hunion ▸ hTsub) hTne hmin_bip
        exact no_tree16_in_L4 h4 h8 h16 w (fun i => hTsub (hwT i)) hwinj
          e01 e12 e23 e34 e45 e56 e67 e78 e89 e9_10 e10_11 e11_12 e0_13 e6_14 e12_15)
    simpa using h
  calc ∑ v ∈ L4, (L4.filter (G.Adj v)).card
      ≤ 2 * ∑ v ∈ L4, (L4.filter (R v)).card := hcut
    _ ≤ 2 * (8 * L4.card) := Nat.mul_le_mul_left 2 hcut_deg
    _ = 16 * L4.card := by omega

end Erdos64Diam4
