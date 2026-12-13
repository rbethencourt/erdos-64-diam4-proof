module

public import Erdos64Diam4.Basic

/-!
# BFS Layer Decomposition and Degeneracy Bounds for Layers `L₀`–`L₃`

Given a root `v₀ : V`, partitions vertices by distance `G.edist v₀ v = k` into BFS layers
`L₀, L₁, L₂, L₃, L₄`, constructs BFS tree parent maps `p₂, q₃, r₃, s₄, q₄, r₄`, and proves
under `NoC4 G` and `NoC8 G`:
- `∑ v ∈ L₁, deg_{L₁}(v) ≤ |L₁|`
- `∑ v ∈ L₂, deg_{L₁}(v) = |L₂|` and `∑ v ∈ L₁, deg_{L₂}(v) = |L₂|`
- `∑ v ∈ L₂, deg_{L₂}(v) ≤ 6 |L₂|` (3-degenerate)
- `∑ v ∈ L₂, deg_{L₃}(v) + ∑ v ∈ L₃, deg_{L₂}(v) ≤ 4 (|L₂| + |L₃|)` (2-degenerate)
- `∑ v ∈ L₃, deg_{L₃}(v) ≤ 6 |L₃|` (3-degenerate)
- `∑ v ∈ L₃, deg_{L₄}(v) + ∑ v ∈ L₄, deg_{L₃}(v) ≤ 4 (|L₃| + |L₄|)` (2-degenerate)

As an immediate corollary, proves the Radius-3 World Record (`δ(G) ≥ 12, rad(G) ≤ 3 → C_4 ∨ C_8`),
which covers graphs of diameter up to 6.
-/

@[expose] public section

namespace Erdos64Diam4

variable {V : Type*} {G : SimpleGraph V}

/-! ### BFS Layers and Basic Distance Properties -/

/-- The `k`-th BFS layer around root `v₀`. -/
noncomputable def layer [Fintype V] (G : SimpleGraph V) (v₀ : V) (k : ℕ) : Finset V := by
  classical
  exact Finset.univ.filter (fun v => G.edist v₀ v = (k : ℕ∞))

lemma mem_layer_iff [Fintype V] {v₀ v : V} {k : ℕ} :
    v ∈ layer G v₀ k ↔ G.edist v₀ v = (k : ℕ∞) := by
  classical
  simp [layer]

lemma layer_disjoint [Fintype V] {v₀ : V} {i j : ℕ} (hij : i ≠ j) :
    Disjoint (layer G v₀ i) (layer G v₀ j) := by
  rw [Finset.disjoint_left]
  intro v hvi hvj
  rw [mem_layer_iff] at hvi hvj
  have hEq : (i : ℕ∞) = (j : ℕ∞) := hvi.symm.trans hvj
  exact hij (Nat.cast_injective hEq)

lemma ne_of_mem_layer [Fintype V] {v₀ u v : V} {i j : ℕ} (hij : i ≠ j)
    (hu : u ∈ layer G v₀ i) (hv : v ∈ layer G v₀ j) : u ≠ v :=
  fun h => Finset.disjoint_left.mp (layer_disjoint hij) hu (h ▸ hv)

lemma layer_zero_eq [Fintype V] [DecidableEq V] {v₀ : V} :
    layer G v₀ 0 = {v₀} := by
  ext v
  simp only [mem_layer_iff, Nat.cast_zero, Finset.mem_singleton, SimpleGraph.edist_eq_zero_iff]
  exact eq_comm

lemma mem_layer_one_iff [Fintype V] {v₀ v : V} :
    v ∈ layer G v₀ 1 ↔ G.Adj v₀ v := by
  rw [mem_layer_iff, Nat.cast_one, SimpleGraph.edist_eq_one_iff_adj]

lemma edist_adj_le_succ {v₀ u v : V} (huv : G.Adj u v) :
    G.edist v₀ v ≤ G.edist v₀ u + 1 := by
  have h1 : G.edist u v = 1 := SimpleGraph.edist_eq_one_iff_adj.mpr huv
  calc G.edist v₀ v ≤ G.edist v₀ u + G.edist u v := SimpleGraph.edist_triangle
    _ = G.edist v₀ u + 1 := by rw [h1]

lemma layer_adj_close [Fintype V] {v₀ u v : V} {i j : ℕ}
    (hu : u ∈ layer G v₀ i) (hv : v ∈ layer G v₀ j) (huv : G.Adj u v) :
    i ≤ j + 1 ∧ j ≤ i + 1 := by
  rw [mem_layer_iff] at hu hv
  have h1 : G.edist v₀ v ≤ G.edist v₀ u + 1 := edist_adj_le_succ huv
  have h2 : G.edist v₀ u ≤ G.edist v₀ v + 1 := edist_adj_le_succ huv.symm
  rw [hu, hv] at h1 h2
  have h1' : (j : ℕ∞) ≤ ((i + 1 : ℕ) : ℕ∞) := by simpa [Nat.cast_add] using h1
  have h2' : (i : ℕ∞) ≤ ((j + 1 : ℕ) : ℕ∞) := by simpa [Nat.cast_add] using h2
  exact ⟨Nat.cast_le.mp h2', Nat.cast_le.mp h1'⟩

lemma exists_parent_in_prev_layer [Fintype V] {v₀ v : V} {k : ℕ}
    (hv : v ∈ layer G v₀ (k + 1)) :
    ∃ p ∈ layer G v₀ k, G.Adj p v := by
  rw [mem_layer_iff] at hv
  have hsym : G.edist v v₀ = ((k + 1 : ℕ) : ℕ∞) := by
    rw [SimpleGraph.edist_comm]; exact hv
  have hne_top : G.edist v v₀ ≠ ⊤ := by rw [hsym]; exact ENat.natCast_ne_top _
  obtain ⟨w, hw⟩ := G.exists_walk_of_edist_ne_top hne_top
  have hlen : w.length = k + 1 := by
    have hEq : (w.length : ℕ∞) = ((k + 1 : ℕ) : ℕ∞) := hw.trans hsym
    exact Nat.cast_injective hEq
  cases w with
  | nil => simp at hlen
  | @cons _ p _ hvp w' =>
    simp only [SimpleGraph.Walk.length_cons, Nat.add_right_cancel_iff] at hlen
    have hle : G.edist v₀ p ≤ (k : ℕ∞) := by
      rw [SimpleGraph.edist_comm, ← hlen]
      exact SimpleGraph.edist_le w'
    have hge : ((k + 1 : ℕ) : ℕ∞) ≤ G.edist v₀ p + 1 := by
      rw [← hv]
      exact edist_adj_le_succ hvp.symm
    have hge' : (k : ℕ∞) ≤ G.edist v₀ p := by
      cases hdp : G.edist v₀ p with
      | top => simp
      | coe m =>
        rw [hdp] at hge
        have hm : k + 1 ≤ m + 1 := by exact_mod_cast hge
        exact_mod_cast (show k ≤ m by omega)
    exact ⟨p, mem_layer_iff.mpr (le_antisymm hle hge'), hvp.symm⟩

/-! ### BFS Tree Parent Functions -/

/-- Chosen parent of `v ∈ L₂` in `L₁`. -/
noncomputable def p2 [Fintype V] (G : SimpleGraph V) (v₀ v : V) : V :=
  letI := Classical.dec
  if hv : v ∈ layer G v₀ 2 then
    Classical.choose (exists_parent_in_prev_layer hv)
  else v₀

lemma p2_mem [Fintype V] {v₀ v : V} (hv : v ∈ layer G v₀ 2) :
    p2 G v₀ v ∈ layer G v₀ 1 := by
  unfold p2
  simp only [hv, ↓reduceDIte]
  exact (Classical.choose_spec (exists_parent_in_prev_layer hv)).1

lemma p2_adj [Fintype V] {v₀ v : V} (hv : v ∈ layer G v₀ 2) :
    G.Adj (p2 G v₀ v) v := by
  unfold p2
  simp only [hv, ↓reduceDIte]
  exact (Classical.choose_spec (exists_parent_in_prev_layer hv)).2

/-- Under `NoC4 G`, every vertex in `L₂` has a unique neighbor in `L₁`. -/
lemma p2_unique [Fintype V] (h4 : NoC4 G) {v₀ v a : V}
    (hv : v ∈ layer G v₀ 2) (ha : a ∈ layer G v₀ 1) (hav : G.Adj a v) :
    a = p2 G v₀ v := by
  by_contra hne
  have hp1 : p2 G v₀ v ∈ layer G v₀ 1 := p2_mem hv
  have hv0v : v₀ ≠ v := by
    have hv0 : v₀ ∈ layer G v₀ 0 := mem_layer_iff.mpr (by simp)
    exact ne_of_mem_layer (by omega) hv0 hv
  exact h4 hv0v hne (mem_layer_one_iff.mp ha) hav (p2_adj hv).symm (mem_layer_one_iff.mp hp1).symm

/-- Chosen parent of `v ∈ L₃` in `L₂`. -/
noncomputable def q3 [Fintype V] (G : SimpleGraph V) (v₀ v : V) : V :=
  letI := Classical.dec
  if hv : v ∈ layer G v₀ 3 then
    Classical.choose (exists_parent_in_prev_layer hv)
  else v₀

lemma q3_mem [Fintype V] {v₀ v : V} (hv : v ∈ layer G v₀ 3) :
    q3 G v₀ v ∈ layer G v₀ 2 := by
  unfold q3
  simp only [hv, ↓reduceDIte]
  exact (Classical.choose_spec (exists_parent_in_prev_layer hv)).1

lemma q3_adj [Fintype V] {v₀ v : V} (hv : v ∈ layer G v₀ 3) :
    G.Adj (q3 G v₀ v) v := by
  unfold q3
  simp only [hv, ↓reduceDIte]
  exact (Classical.choose_spec (exists_parent_in_prev_layer hv)).2

/-- `L₁`-ancestor of `v ∈ L₃`. -/
noncomputable def r3 [Fintype V] (G : SimpleGraph V) (v₀ v : V) : V :=
  p2 G v₀ (q3 G v₀ v)

lemma r3_mem [Fintype V] {v₀ v : V} (hv : v ∈ layer G v₀ 3) :
    r3 G v₀ v ∈ layer G v₀ 1 := p2_mem (q3_mem hv)

lemma r3_adj_q3 [Fintype V] {v₀ v : V} (hv : v ∈ layer G v₀ 3) :
    G.Adj (r3 G v₀ v) (q3 G v₀ v) := p2_adj (q3_mem hv)

/-- Chosen parent of `v ∈ L₄` in `L₃`. -/
noncomputable def s4 [Fintype V] (G : SimpleGraph V) (v₀ v : V) : V :=
  letI := Classical.dec
  if hv : v ∈ layer G v₀ 4 then
    Classical.choose (exists_parent_in_prev_layer hv)
  else v₀

lemma s4_mem [Fintype V] {v₀ v : V} (hv : v ∈ layer G v₀ 4) :
    s4 G v₀ v ∈ layer G v₀ 3 := by
  unfold s4
  simp only [hv, ↓reduceDIte]
  exact (Classical.choose_spec (exists_parent_in_prev_layer hv)).1

lemma s4_adj [Fintype V] {v₀ v : V} (hv : v ∈ layer G v₀ 4) :
    G.Adj (s4 G v₀ v) v := by
  unfold s4
  simp only [hv, ↓reduceDIte]
  exact (Classical.choose_spec (exists_parent_in_prev_layer hv)).2

/-- `L₂`-ancestor of `v ∈ L₄`. -/
noncomputable def q4 [Fintype V] (G : SimpleGraph V) (v₀ v : V) : V :=
  q3 G v₀ (s4 G v₀ v)

lemma q4_mem [Fintype V] {v₀ v : V} (hv : v ∈ layer G v₀ 4) :
    q4 G v₀ v ∈ layer G v₀ 2 := q3_mem (s4_mem hv)

lemma q4_adj_s4 [Fintype V] {v₀ v : V} (hv : v ∈ layer G v₀ 4) :
    G.Adj (q4 G v₀ v) (s4 G v₀ v) := q3_adj (s4_mem hv)

/-- `L₁`-ancestor of `v ∈ L₄`. -/
noncomputable def r4 [Fintype V] (G : SimpleGraph V) (v₀ v : V) : V :=
  p2 G v₀ (q4 G v₀ v)

lemma r4_mem [Fintype V] {v₀ v : V} (hv : v ∈ layer G v₀ 4) :
    r4 G v₀ v ∈ layer G v₀ 1 := p2_mem (q4_mem hv)

lemma r4_adj_q4 [Fintype V] {v₀ v : V} (hv : v ∈ layer G v₀ 4) :
    G.Adj (r4 G v₀ v) (q4 G v₀ v) := p2_adj (q4_mem hv)

/-! ### Degree-Sum Bounds for `L₀, L₁, L₂, L₃` and Between Layers -/

/-- Handshaking between two disjoint `Finset`s: sum of cross-degrees is symmetric. -/
lemma sum_cross_deg_comm [DecidableEq V] [DecidableRel G.Adj] (A B : Finset V) :
    ∑ a ∈ A, (B.filter (G.Adj a)).card = ∑ b ∈ B, (A.filter (G.Adj b)).card := by
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro a _
  simp [G.adj_comm]

/-- Relating sum of cross-degrees to internal bipartite degree sum on `A ∪ B`. -/
lemma sum_cross_deg_eq_bip_sum [DecidableEq V] [DecidableRel G.Adj] {A B : Finset V}
    (hdisj : Disjoint A B) :
    ∑ a ∈ A, (B.filter (G.Adj a)).card + ∑ b ∈ B, (A.filter (G.Adj b)).card =
      ∑ v ∈ A ∪ B,
        ((A ∪ B).filter (fun u => G.Adj v u ∧ ((v ∈ A ∧ u ∈ B) ∨ (v ∈ B ∧ u ∈ A)))).card := by
  rw [Finset.sum_union hdisj]
  congr 1
  · apply Finset.sum_congr rfl
    intro a ha
    congr 1
    ext u
    simp only [Finset.mem_filter, Finset.mem_union]
    have haB : a ∉ B := Finset.disjoint_left.mp hdisj ha
    constructor
    · rintro ⟨huB, hau⟩
      exact ⟨Or.inr huB, hau, Or.inl ⟨ha, huB⟩⟩
    · rintro ⟨_, hau, ⟨_, huB⟩ | ⟨haB', _⟩⟩
      · exact ⟨huB, hau⟩
      · exact absurd haB' haB
  · apply Finset.sum_congr rfl
    intro b hb
    congr 1
    ext u
    simp only [Finset.mem_filter, Finset.mem_union]
    have hbA : b ∉ A := Finset.disjoint_right.mp hdisj hb
    constructor
    · rintro ⟨huA, hbu⟩
      exact ⟨Or.inl huA, hbu, Or.inr ⟨hb, huA⟩⟩
    · rintro ⟨_, hbu, ⟨hbA', _⟩ | ⟨_, huA⟩⟩
      · exact absurd hbA' hbA
      · exact ⟨huA, hbu⟩

lemma sum_deg_L0_L1 [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (v₀ : V) :
    ∑ v ∈ layer G v₀ 0, ((layer G v₀ 1).filter (G.Adj v)).card = (layer G v₀ 1).card ∧
    ∑ v ∈ layer G v₀ 1, ((layer G v₀ 0).filter (G.Adj v)).card = (layer G v₀ 1).card := by
  have h1 : ∑ v ∈ layer G v₀ 0, ((layer G v₀ 1).filter (G.Adj v)).card = (layer G v₀ 1).card := by
    rw [layer_zero_eq, Finset.sum_singleton]
    congr 1
    ext u
    simp only [Finset.mem_filter, and_iff_left_iff_imp]
    exact mem_layer_one_iff.mp
  exact ⟨h1, by rw [← sum_cross_deg_comm, h1]⟩

lemma sum_deg_L1_le [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (h4 : NoC4 G) (v₀ : V) :
    ∑ v ∈ layer G v₀ 1, ((layer G v₀ 1).filter (G.Adj v)).card ≤ (layer G v₀ 1).card := by
  have hle : ∀ v ∈ layer G v₀ 1, ((layer G v₀ 1).filter (G.Adj v)).card ≤ 1 := by
    intro v hv
    rw [Finset.card_le_one]
    intro a ha b hb
    obtain ⟨ha1, hva⟩ := Finset.mem_filter.mp ha
    obtain ⟨hb1, hvb⟩ := Finset.mem_filter.mp hb
    by_contra hab
    have hv0v : v₀ ≠ v := (mem_layer_one_iff.mp hv).ne
    exact h4 hv0v hab (mem_layer_one_iff.mp ha1) hva.symm hvb (mem_layer_one_iff.mp hb1).symm
  calc ∑ v ∈ layer G v₀ 1, ((layer G v₀ 1).filter (G.Adj v)).card
      ≤ ∑ _v ∈ layer G v₀ 1, 1 := Finset.sum_le_sum hle
    _ = (layer G v₀ 1).card := by simp

lemma sum_deg_L1_L2 [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (h4 : NoC4 G) (v₀ : V) :
    ∑ v ∈ layer G v₀ 2, ((layer G v₀ 1).filter (G.Adj v)).card = (layer G v₀ 2).card ∧
    ∑ v ∈ layer G v₀ 1, ((layer G v₀ 2).filter (G.Adj v)).card = (layer G v₀ 2).card := by
  have h1 : ∑ v ∈ layer G v₀ 2, ((layer G v₀ 1).filter (G.Adj v)).card = (layer G v₀ 2).card := by
    have heq : ∀ v ∈ layer G v₀ 2, ((layer G v₀ 1).filter (G.Adj v)).card = 1 := by
      intro v hv
      have hfilt : (layer G v₀ 1).filter (G.Adj v) = {p2 G v₀ v} := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨ha1, hva⟩
          exact p2_unique h4 hv ha1 hva.symm
        · rintro rfl
          exact ⟨p2_mem hv, (p2_adj hv).symm⟩
      rw [hfilt, Finset.card_singleton]
    calc ∑ v ∈ layer G v₀ 2, ((layer G v₀ 1).filter (G.Adj v)).card
        = ∑ _v ∈ layer G v₀ 2, 1 := Finset.sum_congr rfl heq
      _ = (layer G v₀ 2).card := by simp
  exact ⟨h1, by rw [← sum_cross_deg_comm, h1]⟩

/-- Helper: no 6-step simple path `x0 - x1 - x2 - x3 - x4 - x5 - x6` with `x0, x2, x4, x6 ∈ L₂`
and `x1, x3, x5 ∈ L₂ ∪ L₃` can exist under `NoC4` and `NoC8`. -/
lemma no_path6_even_L2 [Fintype V] (h4 : NoC4 G) (h8 : NoC8 G) {v₀ : V}
    {x0 x1 x2 x3 x4 x5 x6 : V}
    (hx0 : x0 ∈ layer G v₀ 2) (hx2 : x2 ∈ layer G v₀ 2)
    (hx4 : x4 ∈ layer G v₀ 2) (hx6 : x6 ∈ layer G v₀ 2)
    (hx1 : x1 ∈ layer G v₀ 2 ∨ x1 ∈ layer G v₀ 3)
    (hx3 : x3 ∈ layer G v₀ 2 ∨ x3 ∈ layer G v₀ 3)
    (hx5 : x5 ∈ layer G v₀ 2 ∨ x5 ∈ layer G v₀ 3)
    (hnd : [x0, x1, x2, x3, x4, x5, x6].Nodup)
    (h01 : G.Adj x0 x1) (h12 : G.Adj x1 x2) (h23 : G.Adj x2 x3)
    (h34 : G.Adj x3 x4) (h45 : G.Adj x4 x5) (h56 : G.Adj x5 x6) : False := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true, ← ne_eq] at hnd
  rcases hnd with ⟨⟨h01n, h02n, h03n, h04n, h05n, h06n⟩,
    ⟨h12n, h13n, h14n, h15n, h16n⟩,
    ⟨h23n, h24n, h25n, h26n⟩,
    ⟨h34n, h35n, h36n⟩,
    ⟨h45n, h46n⟩, h56n⟩
  have hv0 : v₀ ∈ layer G v₀ 0 := mem_layer_iff.mpr (by simp)
  have hne01 : ∀ {u w : V}, u ∈ layer G v₀ 0 → w ∈ layer G v₀ 1 → u ≠ w :=
    ne_of_mem_layer (by omega)
  have hne0_23 : ∀ {w : V}, (w ∈ layer G v₀ 2 ∨ w ∈ layer G v₀ 3) → v₀ ≠ w := by
    intro w hw
    rcases hw with hw2 | hw3
    · exact ne_of_mem_layer (by omega) hv0 hw2
    · exact ne_of_mem_layer (by omega) hv0 hw3
  have hne1_23 : ∀ {a w : V}, a ∈ layer G v₀ 1 → (w ∈ layer G v₀ 2 ∨ w ∈ layer G v₀ 3) → a ≠ w := by
    intro a w ha hw
    rcases hw with hw2 | hw3
    · exact ne_of_mem_layer (by omega) ha hw2
    · exact ne_of_mem_layer (by omega) ha hw3
  let a0 := p2 G v₀ x0; have ha0 : a0 ∈ layer G v₀ 1 := p2_mem hx0
  let a2 := p2 G v₀ x2; have ha2 : a2 ∈ layer G v₀ 1 := p2_mem hx2
  let a4 := p2 G v₀ x4; have ha4 : a4 ∈ layer G v₀ 1 := p2_mem hx4
  let a6 := p2 G v₀ x6; have ha6 : a6 ∈ layer G v₀ 1 := p2_mem hx6
  by_cases h04 : a0 ≠ a4
  · -- C8: [v₀, a0, x0, x1, x2, x3, x4, a4]
    have hnd8 : [v₀, a0, x0, x1, x2, x3, x4, a4].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_true]
      exact ⟨⟨hne01 hv0 ha0, hne0_23 (Or.inl hx0), hne0_23 hx1, hne0_23 (Or.inl hx2),
              hne0_23 hx3, hne0_23 (Or.inl hx4), hne01 hv0 ha4⟩,
             ⟨hne1_23 ha0 (Or.inl hx0), hne1_23 ha0 hx1, hne1_23 ha0 (Or.inl hx2),
              hne1_23 ha0 hx3, hne1_23 ha0 (Or.inl hx4), h04⟩,
             ⟨h01n, h02n, h03n, h04n, (hne1_23 ha4 (Or.inl hx0)).symm⟩,
             ⟨h12n, h13n, h14n, (hne1_23 ha4 hx1).symm⟩,
             ⟨h23n, h24n, (hne1_23 ha4 (Or.inl hx2)).symm⟩,
             ⟨h34n, (hne1_23 ha4 hx3).symm⟩,
             (hne1_23 ha4 (Or.inl hx4)).symm⟩
    exact h8 hnd8 (mem_layer_one_iff.mp ha0) (p2_adj hx0) h01 h12 h23 h34
      (p2_adj hx4).symm (mem_layer_one_iff.mp ha4).symm
  · push Not at h04
    by_cases h26 : a2 ≠ a6
    · -- C8: [v₀, a2, x2, x3, x4, x5, x6, a6]
      have hnd8 : [v₀, a2, x2, x3, x4, x5, x6, a6].Nodup := by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          List.nodup_nil, not_false_eq_true, and_true]
        exact ⟨⟨hne01 hv0 ha2, hne0_23 (Or.inl hx2), hne0_23 hx3, hne0_23 (Or.inl hx4),
                hne0_23 hx5, hne0_23 (Or.inl hx6), hne01 hv0 ha6⟩,
               ⟨hne1_23 ha2 (Or.inl hx2), hne1_23 ha2 hx3, hne1_23 ha2 (Or.inl hx4),
                hne1_23 ha2 hx5, hne1_23 ha2 (Or.inl hx6), h26⟩,
               ⟨h23n, h24n, h25n, h26n, (hne1_23 ha6 (Or.inl hx2)).symm⟩,
               ⟨h34n, h35n, h36n, (hne1_23 ha6 hx3).symm⟩,
               ⟨h45n, h46n, (hne1_23 ha6 (Or.inl hx4)).symm⟩,
               ⟨h56n, (hne1_23 ha6 hx5).symm⟩,
               (hne1_23 ha6 (Or.inl hx6)).symm⟩
      exact h8 hnd8 (mem_layer_one_iff.mp ha2) (p2_adj hx2) h23 h34 h45 h56
        (p2_adj hx6).symm (mem_layer_one_iff.mp ha6).symm
    · push Not at h26
      by_cases h02 : a0 = a2
      · -- C4: [a0, x0, x1, x2]
        have ha0x2 : G.Adj a0 x2 := h02 ▸ p2_adj hx2
        exact h4 (hne1_23 ha0 hx1) h02n (p2_adj hx0) h01 h12 ha0x2.symm
      · -- C8: [a0, x0, x1, x2, a2, x6, x5, x4]
        have ha0x4 : G.Adj a0 x4 := h04 ▸ p2_adj hx4
        have ha2x6 : G.Adj a2 x6 := h26 ▸ p2_adj hx6
        have hnd8 : [a0, x0, x1, x2, a2, x6, x5, x4].Nodup := by
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
            List.nodup_nil, not_false_eq_true, and_true]
          exact ⟨⟨hne1_23 ha0 (Or.inl hx0), hne1_23 ha0 hx1, hne1_23 ha0 (Or.inl hx2), h02,
                  hne1_23 ha0 (Or.inl hx6), hne1_23 ha0 hx5, hne1_23 ha0 (Or.inl hx4)⟩,
                 ⟨h01n, h02n, (hne1_23 ha2 (Or.inl hx0)).symm, h06n, h05n, h04n⟩,
                 ⟨h12n, (hne1_23 ha2 hx1).symm, h16n, h15n, h14n⟩,
                 ⟨(hne1_23 ha2 (Or.inl hx2)).symm, h26n, h25n, h24n⟩,
                 ⟨hne1_23 ha2 (Or.inl hx6), hne1_23 ha2 hx5, hne1_23 ha2 (Or.inl hx4)⟩,
                 ⟨h56n.symm, h46n.symm⟩, h45n.symm⟩
        exact h8 hnd8 (p2_adj hx0) h01 h12 (p2_adj hx2).symm ha2x6 h56.symm h45.symm ha0x4.symm

/-- `G[L₂]` is 3-degenerate: internal degree sum is at most `6 * |L₂|`. -/
theorem sum_deg_L2_le [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (h4 : NoC4 G) (h8 : NoC8 G) (v₀ : V) :
    ∑ v ∈ layer G v₀ 2, ((layer G v₀ 2).filter (G.Adj v)).card ≤ 6 * (layer G v₀ 2).card := by
  have h := sum_deg_le_of_degenerate (G.Adj) (fun _ _ hab => hab.symm) (fun u => G.loopless.irrefl u)
    3 (layer G v₀ 2) (by
      intro T hTsub hTne
      by_contra hno
      push Not at hno
      have hmin : ∀ v ∈ T, 4 ≤ (T.filter (G.Adj v)).card := fun v hv => hno v hv
      obtain ⟨x0, x1, x2, x3, x4, x5, x6, hx0, hx1, hx2, hx3, hx4, hx5, hx6,
        hnd, h01, h12, h23, h34, h45, h56⟩ := exists_path6_of_noC4_minDeg_ge_four h4 hTne hmin
      exact no_path6_even_L2 h4 h8 (hTsub hx0) (hTsub hx2) (hTsub hx4) (hTsub hx6)
        (Or.inl (hTsub hx1)) (Or.inl (hTsub hx3)) (Or.inl (hTsub hx5))
        hnd h01 h12 h23 h34 h45 h56)
  simpa using h

/-- `G[L₂, L₃]` is 2-degenerate: cross-degree sum is at most `4 * (|L₂| + |L₃|)`. -/
theorem sum_deg_L2_L3_le [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (h4 : NoC4 G) (h8 : NoC8 G) (v₀ : V) :
    ∑ v ∈ layer G v₀ 2, ((layer G v₀ 3).filter (G.Adj v)).card +
    ∑ v ∈ layer G v₀ 3, ((layer G v₀ 2).filter (G.Adj v)).card ≤
      4 * ((layer G v₀ 2).card + (layer G v₀ 3).card) := by
  have hdisj : Disjoint (layer G v₀ 2) (layer G v₀ 3) := layer_disjoint (by omega)
  rw [sum_cross_deg_eq_bip_sum hdisj, ← Finset.card_union_of_disjoint hdisj]
  let R (u v : V) : Prop :=
    G.Adj u v ∧ ((u ∈ layer G v₀ 2 ∧ v ∈ layer G v₀ 3) ∨ (u ∈ layer G v₀ 3 ∧ v ∈ layer G v₀ 2))
  have h := sum_deg_le_of_degenerate R
    (fun _ _ ⟨hab, hs⟩ => ⟨hab.symm, by tauto⟩)
    (fun u ⟨huu, _⟩ => G.loopless.irrefl u huu)
    2 (layer G v₀ 2 ∪ layer G v₀ 3) (by
      intro T hTsub hTne
      by_contra hno
      push Not at hno
      have hmin : ∀ v ∈ T, 3 ≤ (T.filter (R v)).card := fun v hv => hno v hv
      obtain ⟨a0, b1, a2, b3, a4, b5, a6, ha0, hb1, ha2, hb3, ha4, hb5, ha6,
        hnd, h01, h12, h23, h34, h45, h56⟩ :=
        exists_bip_path6_of_noC4_minDeg_ge_three h4 hdisj hTsub hTne hmin
      exact no_path6_even_L2 h4 h8 ha0 ha2 ha4 ha6
        (Or.inr hb1) (Or.inr hb3) (Or.inr hb5) hnd h01 h12 h23 h34 h45 h56)
  simpa using h

/-- Helper: no 6-step simple path `x0 - x1 - x2 - x3 - x4 - x5 - x6` with `x0, x2, x4, x6 ∈ L₃`
and `x1, x3, x5 ∈ L₃ ∪ L₄` can exist under `NoC4` and `NoC8`. -/
lemma no_path6_even_L3 [Fintype V] (h4 : NoC4 G) (h8 : NoC8 G) {v₀ : V}
    {x0 x1 x2 x3 x4 x5 x6 : V}
    (hx0 : x0 ∈ layer G v₀ 3) (hx2 : x2 ∈ layer G v₀ 3)
    (hx4 : x4 ∈ layer G v₀ 3) (hx6 : x6 ∈ layer G v₀ 3)
    (hx1 : x1 ∈ layer G v₀ 3 ∨ x1 ∈ layer G v₀ 4)
    (hx3 : x3 ∈ layer G v₀ 3 ∨ x3 ∈ layer G v₀ 4)
    (hx5 : x5 ∈ layer G v₀ 3 ∨ x5 ∈ layer G v₀ 4)
    (hnd : [x0, x1, x2, x3, x4, x5, x6].Nodup)
    (h01 : G.Adj x0 x1) (h12 : G.Adj x1 x2) (h23 : G.Adj x2 x3)
    (h34 : G.Adj x3 x4) (h45 : G.Adj x4 x5) (h56 : G.Adj x5 x6) : False := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true, ← ne_eq] at hnd
  rcases hnd with ⟨⟨h01n, h02n, h03n, h04n, h05n, h06n⟩,
    ⟨h12n, h13n, h14n, h15n, h16n⟩,
    ⟨h23n, h24n, h25n, h26n⟩,
    ⟨h34n, h35n, h36n⟩,
    ⟨h45n, h46n⟩, h56n⟩
  have hv0 : v₀ ∈ layer G v₀ 0 := mem_layer_iff.mpr (by simp)
  have hne01 : ∀ {u w : V}, u ∈ layer G v₀ 0 → w ∈ layer G v₀ 1 → u ≠ w :=
    ne_of_mem_layer (by omega)
  have hne02 : ∀ {u w : V}, u ∈ layer G v₀ 0 → w ∈ layer G v₀ 2 → u ≠ w :=
    ne_of_mem_layer (by omega)
  have hne12 : ∀ {u w : V}, u ∈ layer G v₀ 1 → w ∈ layer G v₀ 2 → u ≠ w :=
    ne_of_mem_layer (by omega)
  have hne0_34 : ∀ {w : V}, (w ∈ layer G v₀ 3 ∨ w ∈ layer G v₀ 4) → v₀ ≠ w := by
    intro w hw; rcases hw with h | h <;> exact ne_of_mem_layer (by omega) hv0 h
  have hne1_34 : ∀ {a w : V}, a ∈ layer G v₀ 1 → (w ∈ layer G v₀ 3 ∨ w ∈ layer G v₀ 4) → a ≠ w := by
    intro a w ha hw; rcases hw with h | h <;> exact ne_of_mem_layer (by omega) ha h
  have hne2_34 : ∀ {b w : V}, b ∈ layer G v₀ 2 → (w ∈ layer G v₀ 3 ∨ w ∈ layer G v₀ 4) → b ≠ w := by
    intro b w hb hw; rcases hw with h | h <;> exact ne_of_mem_layer (by omega) hb h
  -- Step 1: For any 2-step path u - m - w with u, w ∈ L₃, m ∈ L₃ ∪ L₄, we must have r3 u = r3 w!
  have hstep2_eq_r : ∀ {u m w : V},
      u ∈ layer G v₀ 3 → (m ∈ layer G v₀ 3 ∨ m ∈ layer G v₀ 4) → w ∈ layer G v₀ 3 →
      u ≠ m → u ≠ w → m ≠ w → G.Adj u m → G.Adj m w → r3 G v₀ u = r3 G v₀ w := by
    intro u m w hu hm hw hum huw hmw h1 h2
    by_contra hrne
    have hqu : q3 G v₀ u ∈ layer G v₀ 2 := q3_mem hu
    have hqw : q3 G v₀ w ∈ layer G v₀ 2 := q3_mem hw
    have hru : r3 G v₀ u ∈ layer G v₀ 1 := r3_mem hu
    have hrw : r3 G v₀ w ∈ layer G v₀ 1 := r3_mem hw
    have hqne : q3 G v₀ u ≠ q3 G v₀ w := fun hq => hrne (by simp only [r3, hq])
    -- C8: [v₀, r3 u, q3 u, u, m, w, q3 w, r3 w]
    have hnd8 : [v₀, r3 G v₀ u, q3 G v₀ u, u, m, w, q3 G v₀ w, r3 G v₀ w].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_true]
      exact ⟨⟨hne01 hv0 hru, hne02 hv0 hqu, hne0_34 (Or.inl hu), hne0_34 hm, hne0_34 (Or.inl hw),
              hne02 hv0 hqw, hne01 hv0 hrw⟩,
             ⟨hne12 hru hqu, hne1_34 hru (Or.inl hu), hne1_34 hru hm, hne1_34 hru (Or.inl hw),
              hne12 hru hqw, hrne⟩,
             ⟨hne2_34 hqu (Or.inl hu), hne2_34 hqu hm, hne2_34 hqu (Or.inl hw), hqne,
              (hne12 hrw hqu).symm⟩,
             ⟨hum, huw, (hne2_34 hqw (Or.inl hu)).symm, (hne1_34 hrw (Or.inl hu)).symm⟩,
             ⟨hmw, (hne2_34 hqw hm).symm, (hne1_34 hrw hm).symm⟩,
             ⟨(hne2_34 hqw (Or.inl hw)).symm, (hne1_34 hrw (Or.inl hw)).symm⟩,
             (hne12 hrw hqw).symm⟩
    exact h8 hnd8 (mem_layer_one_iff.mp hru) (r3_adj_q3 hu) (q3_adj hu) h1 h2
      (q3_adj hw).symm (r3_adj_q3 hw).symm (mem_layer_one_iff.mp hrw).symm
  have hr02 : r3 G v₀ x0 = r3 G v₀ x2 := hstep2_eq_r hx0 hx1 hx2 h01n h02n h12n h01 h12
  have hr24 : r3 G v₀ x2 = r3 G v₀ x4 := hstep2_eq_r hx2 hx3 hx4 h23n h24n h34n h23 h34
  have hr46 : r3 G v₀ x4 = r3 G v₀ x6 := hstep2_eq_r hx4 hx5 hx6 h45n h46n h56n h45 h56
  -- Step 2: q3 x0 = q3 x4 and q3 x2 = q3 x6 (else C8 through their common r3 ancestor!)
  have hstep4_eq_q : ∀ {u0 u1 u2 u3 u4 : V},
      u0 ∈ layer G v₀ 3 → (u1 ∈ layer G v₀ 3 ∨ u1 ∈ layer G v₀ 4) →
      u2 ∈ layer G v₀ 3 → (u3 ∈ layer G v₀ 3 ∨ u3 ∈ layer G v₀ 4) → u4 ∈ layer G v₀ 3 →
      r3 G v₀ u0 = r3 G v₀ u4 →
      [u0, u1, u2, u3, u4].Nodup →
      G.Adj u0 u1 → G.Adj u1 u2 → G.Adj u2 u3 → G.Adj u3 u4 → q3 G v₀ u0 = q3 G v₀ u4 := by
    intro u0 u1 u2 u3 u4 hu0 hu1 hu2 hu3 hu4 hreq hnd5 ha hb hc hd
    by_contra hqne
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true, ← ne_eq] at hnd5
    rcases hnd5 with ⟨⟨ha1, ha2, ha3, ha4⟩, ⟨hb2, hb3, hb4⟩, ⟨hc3, hc4⟩, hd4⟩
    have hru0 : r3 G v₀ u0 ∈ layer G v₀ 1 := r3_mem hu0
    have hqu0 : q3 G v₀ u0 ∈ layer G v₀ 2 := q3_mem hu0
    have hqu4 : q3 G v₀ u4 ∈ layer G v₀ 2 := q3_mem hu4
    have hr_q4 : G.Adj (r3 G v₀ u0) (q3 G v₀ u4) := hreq ▸ r3_adj_q3 hu4
    -- C8: [r3 u0, q3 u0, u0, u1, u2, u3, u4, q3 u4]
    have hnd8 : [r3 G v₀ u0, q3 G v₀ u0, u0, u1, u2, u3, u4, q3 G v₀ u4].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_true]
      exact ⟨⟨hne12 hru0 hqu0, hne1_34 hru0 (Or.inl hu0), hne1_34 hru0 hu1, hne1_34 hru0 (Or.inl hu2),
              hne1_34 hru0 hu3, hne1_34 hru0 (Or.inl hu4), hne12 hru0 hqu4⟩,
             ⟨hne2_34 hqu0 (Or.inl hu0), hne2_34 hqu0 hu1, hne2_34 hqu0 (Or.inl hu2),
              hne2_34 hqu0 hu3, hne2_34 hqu0 (Or.inl hu4), hqne⟩,
             ⟨ha1, ha2, ha3, ha4, (hne2_34 hqu4 (Or.inl hu0)).symm⟩,
             ⟨hb2, hb3, hb4, (hne2_34 hqu4 hu1).symm⟩,
             ⟨hc3, hc4, (hne2_34 hqu4 (Or.inl hu2)).symm⟩,
             ⟨hd4, (hne2_34 hqu4 hu3).symm⟩,
             (hne2_34 hqu4 (Or.inl hu4)).symm⟩
    exact h8 hnd8 (r3_adj_q3 hu0) (q3_adj hu0) ha hb hc hd (q3_adj hu4).symm hr_q4.symm
  have hnd04 : [x0, x1, x2, x3, x4].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true]
    exact ⟨⟨h01n, h02n, h03n, h04n⟩, ⟨h12n, h13n, h14n⟩, ⟨h23n, h24n⟩, h34n⟩
  have hnd26 : [x2, x3, x4, x5, x6].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true]
    exact ⟨⟨h23n, h24n, h25n, h26n⟩, ⟨h34n, h35n, h36n⟩, ⟨h45n, h46n⟩, h56n⟩
  have hq04 : q3 G v₀ x0 = q3 G v₀ x4 :=
    hstep4_eq_q hx0 hx1 hx2 hx3 hx4 (hr02.trans hr24) hnd04 h01 h12 h23 h34
  have hq26 : q3 G v₀ x2 = q3 G v₀ x6 :=
    hstep4_eq_q hx2 hx3 hx4 hx5 hx6 (hr24.trans hr46) hnd26 h23 h34 h45 h56
  -- Step 3: q3 x0 = q3 x2 gives C4; q3 x0 ≠ q3 x2 gives C8!
  let b0 := q3 G v₀ x0; have hb0 : b0 ∈ layer G v₀ 2 := q3_mem hx0
  let b2 := q3 G v₀ x2; have hb2 : b2 ∈ layer G v₀ 2 := q3_mem hx2
  by_cases hb02 : b0 = b2
  · have hb0x2 : G.Adj b0 x2 := hb02 ▸ q3_adj hx2
    exact h4 (hne2_34 hb0 hx1) h02n (q3_adj hx0) h01 h12 hb0x2.symm
  · have hb0x4 : G.Adj b0 x4 := by dsimp [b0]; rw [hq04]; exact q3_adj hx4
    have hb2x6 : G.Adj b2 x6 := by dsimp [b2]; rw [hq26]; exact q3_adj hx6
    have hnd8 : [b0, x0, x1, x2, b2, x6, x5, x4].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_true]
      exact ⟨⟨hne2_34 hb0 (Or.inl hx0), hne2_34 hb0 hx1, hne2_34 hb0 (Or.inl hx2), hb02,
              hne2_34 hb0 (Or.inl hx6), hne2_34 hb0 hx5, hne2_34 hb0 (Or.inl hx4)⟩,
             ⟨h01n, h02n, (hne2_34 hb2 (Or.inl hx0)).symm, h06n, h05n, h04n⟩,
             ⟨h12n, (hne2_34 hb2 hx1).symm, h16n, h15n, h14n⟩,
             ⟨(hne2_34 hb2 (Or.inl hx2)).symm, h26n, h25n, h24n⟩,
             ⟨hne2_34 hb2 (Or.inl hx6), hne2_34 hb2 hx5, hne2_34 hb2 (Or.inl hx4)⟩,
             ⟨h56n.symm, h46n.symm⟩, h45n.symm⟩
    exact h8 hnd8 (q3_adj hx0) h01 h12 (q3_adj hx2).symm hb2x6 h56.symm h45.symm hb0x4.symm

/-- `G[L₃]` is 3-degenerate: internal degree sum is at most `6 * |L₃|`. -/
theorem sum_deg_L3_le [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (h4 : NoC4 G) (h8 : NoC8 G) (v₀ : V) :
    ∑ v ∈ layer G v₀ 3, ((layer G v₀ 3).filter (G.Adj v)).card ≤ 6 * (layer G v₀ 3).card := by
  have h := sum_deg_le_of_degenerate (G.Adj) (fun _ _ hab => hab.symm) (fun u => G.loopless.irrefl u)
    3 (layer G v₀ 3) (by
      intro T hTsub hTne
      by_contra hno
      push Not at hno
      have hmin : ∀ v ∈ T, 4 ≤ (T.filter (G.Adj v)).card := fun v hv => hno v hv
      obtain ⟨x0, x1, x2, x3, x4, x5, x6, hx0, hx1, hx2, hx3, hx4, hx5, hx6,
        hnd, h01, h12, h23, h34, h45, h56⟩ := exists_path6_of_noC4_minDeg_ge_four h4 hTne hmin
      exact no_path6_even_L3 h4 h8 (hTsub hx0) (hTsub hx2) (hTsub hx4) (hTsub hx6)
        (Or.inl (hTsub hx1)) (Or.inl (hTsub hx3)) (Or.inl (hTsub hx5))
        hnd h01 h12 h23 h34 h45 h56)
  simpa using h

/-- `G[L₃, L₄]` is 2-degenerate: cross-degree sum is at most `4 * (|L₃| + |L₄|)`. -/
theorem sum_deg_L3_L4_le [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (h4 : NoC4 G) (h8 : NoC8 G) (v₀ : V) :
    ∑ v ∈ layer G v₀ 3, ((layer G v₀ 4).filter (G.Adj v)).card +
    ∑ v ∈ layer G v₀ 4, ((layer G v₀ 3).filter (G.Adj v)).card ≤
      4 * ((layer G v₀ 3).card + (layer G v₀ 4).card) := by
  have hdisj : Disjoint (layer G v₀ 3) (layer G v₀ 4) := layer_disjoint (by omega)
  rw [sum_cross_deg_eq_bip_sum hdisj, ← Finset.card_union_of_disjoint hdisj]
  let R (u v : V) : Prop :=
    G.Adj u v ∧ ((u ∈ layer G v₀ 3 ∧ v ∈ layer G v₀ 4) ∨ (u ∈ layer G v₀ 4 ∧ v ∈ layer G v₀ 3))
  have h := sum_deg_le_of_degenerate R
    (fun _ _ ⟨hab, hs⟩ => ⟨hab.symm, by tauto⟩)
    (fun u ⟨huu, _⟩ => G.loopless.irrefl u huu)
    2 (layer G v₀ 3 ∪ layer G v₀ 4) (by
      intro T hTsub hTne
      by_contra hno
      push Not at hno
      have hmin : ∀ v ∈ T, 3 ≤ (T.filter (R v)).card := fun v hv => hno v hv
      obtain ⟨a0, b1, a2, b3, a4, b5, a6, ha0, hb1, ha2, hb3, ha4, hb5, ha6,
        hnd, h01, h12, h23, h34, h45, h56⟩ :=
        exists_bip_path6_of_noC4_minDeg_ge_three h4 hdisj hTsub hTne hmin
      exact no_path6_even_L3 h4 h8 ha0 ha2 ha4 ha6
        (Or.inr hb1) (Or.inr hb3) (Or.inr hb5) hnd h01 h12 h23 h34 h45 h56)
  simpa using h

/-! ### Immediate Bonus Theorem: Radius ≤ 3 (Diameter up to 6!) -/

/--
Every finite graph with `G.minDegree ≥ 12` and radius at most `3` (`∃ v₀, ∀ v, G.edist v₀ v ≤ 3`,
which allows diameter up to `6`) contains a simple cycle of length `4` or `8`.
-/
theorem rad_le_three_four_or_eight [Fintype V] [DecidableRel G.Adj]
    (hdeg : G.minDegree ≥ 12) (hrad : ∃ v₀ : V, ∀ v : V, G.edist v₀ v ≤ 3) :
    ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ (c.length = 4 ∨ c.length = 8) := by
  classical
  by_contra hno
  have h4 : NoC4 G := noC4_of_no_4_8 hno
  have h8 : NoC8 G := noC8_of_no_4_8 hno
  obtain ⟨v₀, hv₀⟩ := hrad
  let L0 := layer G v₀ 0
  let L1 := layer G v₀ 1
  let L2 := layer G v₀ 2
  let L3 := layer G v₀ 3
  have hpart : (Finset.univ : Finset V) = L0 ∪ (L1 ∪ (L2 ∪ L3)) := by
    ext v
    simp only [Finset.mem_univ, Finset.mem_union, L0, L1, L2, L3, mem_layer_iff, true_iff]
    have hle := hv₀ v
    cases hd : G.edist v₀ v with
    | top => rw [hd] at hle; exact absurd hle (by decide)
    | coe m =>
      rw [hd] at hle
      have hm : m ≤ 3 := by exact_mod_cast hle
      have : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> simp
  have hd01 : Disjoint L0 L1 := layer_disjoint (by omega)
  have hd02 : Disjoint L0 L2 := layer_disjoint (by omega)
  have hd03 : Disjoint L0 L3 := layer_disjoint (by omega)
  have hd12 : Disjoint L1 L2 := layer_disjoint (by omega)
  have hd13 : Disjoint L1 L3 := layer_disjoint (by omega)
  have hd23 : Disjoint L2 L3 := layer_disjoint (by omega)
  have hcard : Fintype.card V = L0.card + L1.card + L2.card + L3.card := by
    rw [← Finset.card_univ, hpart,
      Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hd01,
        Finset.disjoint_union_right.mpr ⟨hd02, hd03⟩⟩),
      Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hd12, hd13⟩),
      Finset.card_union_of_disjoint hd23]
    omega
  have hL0_card : L0.card = 1 := by simp [L0, layer_zero_eq]
  -- Lower bound: 12 * |V| ≤ ∑ v, G.degree v
  have hlow : 12 * Fintype.card V ≤ ∑ v : V, G.degree v := by
    calc 12 * Fintype.card V
        = ∑ _v : V, 12 := by simp [Nat.mul_comm]
      _ ≤ ∑ v : V, G.degree v :=
        Finset.sum_le_sum (fun v _ => le_trans hdeg (G.minDegree_le_degree v))
  -- Split each vertex's degree by neighbor layer
  have hdeg_eq : ∀ v : V, G.degree v =
      (L0.filter (G.Adj v)).card + (L1.filter (G.Adj v)).card +
      (L2.filter (G.Adj v)).card + (L3.filter (G.Adj v)).card := by
    intro v
    rw [← G.card_neighborFinset_eq_degree]
    have hnf : G.neighborFinset v = (Finset.univ : Finset V).filter (G.Adj v) := by
      ext u; simp [SimpleGraph.mem_neighborFinset]
    rw [hnf, hpart, Finset.filter_union, Finset.filter_union, Finset.filter_union,
      Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr
        ⟨(Finset.disjoint_filter_filter hd01), Finset.disjoint_union_right.mpr
          ⟨Finset.disjoint_filter_filter hd02, Finset.disjoint_filter_filter hd03⟩⟩),
      Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr
        ⟨Finset.disjoint_filter_filter hd12, Finset.disjoint_filter_filter hd13⟩),
      Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hd23)]
    omega
  -- Zero cross-degrees between non-adjacent layers
  have hzero : ∀ {i j : ℕ}, (i + 1 < j ∨ j + 1 < i) →
      ∑ v ∈ layer G v₀ i, ((layer G v₀ j).filter (G.Adj v)).card = 0 := by
    intro i j hfar
    apply Finset.sum_eq_zero
    intro v hv
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro u hu hvu
    have hcl := layer_adj_close hv hu hvu
    omega
  have hzero00 : ∑ v ∈ L0, (L0.filter (G.Adj v)).card = 0 := by
    apply Finset.sum_eq_zero
    intro v hv
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro u hu hvu
    rw [show L0 = {v₀} from layer_zero_eq, Finset.mem_singleton] at hv hu
    subst hv hu; exact G.loopless.irrefl _ hvu
  -- Sum over all vertices split into L0, L1, L2, L3
  have hsum_all : ∑ v : V, G.degree v =
      (∑ v ∈ L0, (L1.filter (G.Adj v)).card) +
      (∑ v ∈ L1, (L0.filter (G.Adj v)).card) +
      (∑ v ∈ L1, (L1.filter (G.Adj v)).card) +
      (∑ v ∈ L1, (L2.filter (G.Adj v)).card) +
      (∑ v ∈ L2, (L1.filter (G.Adj v)).card) +
      (∑ v ∈ L2, (L2.filter (G.Adj v)).card) +
      (∑ v ∈ L2, (L3.filter (G.Adj v)).card + ∑ v ∈ L3, (L2.filter (G.Adj v)).card) +
      (∑ v ∈ L3, (L3.filter (G.Adj v)).card) := by
    have hstep : ∀ S : Finset V, ∑ v ∈ S, G.degree v =
        ∑ v ∈ S, (L0.filter (G.Adj v)).card + ∑ v ∈ S, (L1.filter (G.Adj v)).card +
        ∑ v ∈ S, (L2.filter (G.Adj v)).card + ∑ v ∈ S, (L3.filter (G.Adj v)).card := by
      intro S
      simp_rw [hdeg_eq, Finset.sum_add_distrib]
    conv_lhs => rw [show (Finset.univ : Finset V) = L0 ∪ (L1 ∪ (L2 ∪ L3)) from hpart]
    rw [Finset.sum_union (Finset.disjoint_union_right.mpr ⟨hd01,
          Finset.disjoint_union_right.mpr ⟨hd02, hd03⟩⟩),
        Finset.sum_union (Finset.disjoint_union_right.mpr ⟨hd12, hd13⟩),
        Finset.sum_union hd23,
        hstep L0, hstep L1, hstep L2, hstep L3]
    have z02 : ∑ v ∈ L0, (L2.filter (G.Adj v)).card = 0 := hzero (Or.inl (by omega))
    have z03 : ∑ v ∈ L0, (L3.filter (G.Adj v)).card = 0 := hzero (Or.inl (by omega))
    have z13 : ∑ v ∈ L1, (L3.filter (G.Adj v)).card = 0 := hzero (Or.inl (by omega))
    have z20 : ∑ v ∈ L2, (L0.filter (G.Adj v)).card = 0 := hzero (Or.inr (by omega))
    have z30 : ∑ v ∈ L3, (L0.filter (G.Adj v)).card = 0 := hzero (Or.inr (by omega))
    have z31 : ∑ v ∈ L3, (L1.filter (G.Adj v)).card = 0 := hzero (Or.inr (by omega))
    omega
  have hb01 := sum_deg_L0_L1 (G := G) v₀
  have hb1 := sum_deg_L1_le h4 v₀
  have hb12 := sum_deg_L1_L2 h4 v₀
  have hb2 := sum_deg_L2_le h4 h8 v₀
  have hb23 := sum_deg_L2_L3_le h4 h8 v₀
  have hb3 := sum_deg_L3_le h4 h8 v₀
  dsimp only [L0, L1, L2, L3] at hcard hL0_card hsum_all
  omega

end Erdos64Diam4
