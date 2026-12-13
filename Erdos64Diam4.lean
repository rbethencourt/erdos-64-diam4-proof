module

public import Erdos64Diam4.Basic
public import Erdos64Diam4.Layers
public import Erdos64Diam4.Layer4

/-!
# Erdős Problem #64: Diameter ≤ 4 and Radius ≤ 4 World Record

Main theorems:
- `Erdos64Diam4.erdos_64.variants.minDegree_ge_twenty_rad_le_four_four_eight_or_sixteen`
  (`δ(G) ≥ 20 ∧ rad(G) ≤ 4 → C_4 ∨ C_8 ∨ C_16`, covering graphs of diameter up to `8`)
- `Erdos64Diam4.erdos_64.variants.minDegree_ge_twenty_rad_le_four`
  (`δ(G) ≥ 20 ∧ rad(G) ≤ 4 → ∃ k ≥ 2, C_{2^k}`)
- `Erdos64Diam4.erdos_64.variants.minDegree_ge_twenty_ediam_le_four_four_eight_or_sixteen`
  (`δ(G) ≥ 20 ∧ ediam(G) ≤ 4 → C_4 ∨ C_8 ∨ C_16`)
- `Erdos64Diam4.erdos_64.variants.minDegree_ge_twenty_ediam_le_four`
  (`δ(G) ≥ 20 ∧ ediam(G) ≤ 4 → ∃ k ≥ 2, C_{2^k}`)

Bonus radius-3 world record (allowing diameter up to `6` with only `C_4 ∨ C_8`):
- `Erdos64Diam4.erdos_64.variants.minDegree_ge_twelve_rad_le_three_four_or_eight`
- `Erdos64Diam4.erdos_64.variants.minDegree_ge_twelve_rad_le_three`
-/

@[expose] public section

namespace Erdos64Diam4

/--
Every finite graph with minimum degree at least `20` and radius at most `4`
(`∃ v₀, ∀ v, G.edist v₀ v ≤ 4`, which allows diameter up to `8`) contains a simple cycle
of length `4`, `8`, or `16`.
-/
theorem erdos_64.variants.minDegree_ge_twenty_rad_le_four_four_eight_or_sixteen :
    ∀ (V : Type*) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
        G.minDegree ≥ 20 → (∃ v₀ : V, ∀ v : V, G.edist v₀ v ≤ 4) →
        ∃ (v : V) (c : G.Walk v v),
            c.IsCycle ∧ (c.length = 4 ∨ c.length = 8 ∨ c.length = 16) := by
  intro V G _ _ hdeg hrad
  classical
  by_contra hno
  have h4 : NoC4 G := noC4_of_no_4_8_16 hno
  have h8 : NoC8 G := noC8_of_no_4_8_16 hno
  have h16 : NoC16 G := noC16_of_no_4_8_16 hno
  obtain ⟨v₀, hv₀⟩ := hrad
  let L0 := layer G v₀ 0
  let L1 := layer G v₀ 1
  let L2 := layer G v₀ 2
  let L3 := layer G v₀ 3
  let L4 := layer G v₀ 4
  have hpart : (Finset.univ : Finset V) = L0 ∪ (L1 ∪ (L2 ∪ (L3 ∪ L4))) := by
    ext v
    simp only [Finset.mem_univ, Finset.mem_union, L0, L1, L2, L3, L4, mem_layer_iff, true_iff]
    have hle := hv₀ v
    cases hd : G.edist v₀ v with
    | top => rw [hd] at hle; exact absurd hle (by decide)
    | coe m =>
      rw [hd] at hle
      have hm : m ≤ 4 := by exact_mod_cast hle
      have : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl <;> simp
  have hd01 : Disjoint L0 L1 := layer_disjoint (by omega)
  have hd02 : Disjoint L0 L2 := layer_disjoint (by omega)
  have hd03 : Disjoint L0 L3 := layer_disjoint (by omega)
  have hd04 : Disjoint L0 L4 := layer_disjoint (by omega)
  have hd12 : Disjoint L1 L2 := layer_disjoint (by omega)
  have hd13 : Disjoint L1 L3 := layer_disjoint (by omega)
  have hd14 : Disjoint L1 L4 := layer_disjoint (by omega)
  have hd23 : Disjoint L2 L3 := layer_disjoint (by omega)
  have hd24 : Disjoint L2 L4 := layer_disjoint (by omega)
  have hd34 : Disjoint L3 L4 := layer_disjoint (by omega)
  have hcard : Fintype.card V = L0.card + L1.card + L2.card + L3.card + L4.card := by
    rw [← Finset.card_univ, hpart,
      Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hd01,
        Finset.disjoint_union_right.mpr ⟨hd02, Finset.disjoint_union_right.mpr ⟨hd03, hd04⟩⟩⟩),
      Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hd12,
        Finset.disjoint_union_right.mpr ⟨hd13, hd14⟩⟩),
      Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hd23, hd24⟩),
      Finset.card_union_of_disjoint hd34]
    omega
  have hL0_card : L0.card = 1 := by simp [L0, layer_zero_eq]
  have hlow : 20 * Fintype.card V ≤ ∑ v : V, G.degree v := by
    calc 20 * Fintype.card V
        = ∑ _v : V, 20 := by simp [Nat.mul_comm]
      _ ≤ ∑ v : V, G.degree v :=
        Finset.sum_le_sum (fun v _ => le_trans hdeg (G.minDegree_le_degree v))
  have hdeg_eq : ∀ v : V, G.degree v =
      (L0.filter (G.Adj v)).card + (L1.filter (G.Adj v)).card +
      (L2.filter (G.Adj v)).card + (L3.filter (G.Adj v)).card +
      (L4.filter (G.Adj v)).card := by
    intro v
    rw [← G.card_neighborFinset_eq_degree]
    have hnf : G.neighborFinset v = (Finset.univ : Finset V).filter (G.Adj v) := by
      ext u; simp [SimpleGraph.mem_neighborFinset]
    rw [hnf, hpart, Finset.filter_union, Finset.filter_union, Finset.filter_union, Finset.filter_union,
      Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr
        ⟨Finset.disjoint_filter_filter hd01, Finset.disjoint_union_right.mpr
          ⟨Finset.disjoint_filter_filter hd02, Finset.disjoint_union_right.mpr
            ⟨Finset.disjoint_filter_filter hd03, Finset.disjoint_filter_filter hd04⟩⟩⟩),
      Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr
        ⟨Finset.disjoint_filter_filter hd12, Finset.disjoint_union_right.mpr
          ⟨Finset.disjoint_filter_filter hd13, Finset.disjoint_filter_filter hd14⟩⟩),
      Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr
        ⟨Finset.disjoint_filter_filter hd23, Finset.disjoint_filter_filter hd24⟩),
      Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hd34)]
    omega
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
  have hsum_all : ∑ v : V, G.degree v =
      (∑ v ∈ L0, (L1.filter (G.Adj v)).card) +
      (∑ v ∈ L1, (L0.filter (G.Adj v)).card) +
      (∑ v ∈ L1, (L1.filter (G.Adj v)).card) +
      (∑ v ∈ L1, (L2.filter (G.Adj v)).card) +
      (∑ v ∈ L2, (L1.filter (G.Adj v)).card) +
      (∑ v ∈ L2, (L2.filter (G.Adj v)).card) +
      (∑ v ∈ L2, (L3.filter (G.Adj v)).card + ∑ v ∈ L3, (L2.filter (G.Adj v)).card) +
      (∑ v ∈ L3, (L3.filter (G.Adj v)).card) +
      (∑ v ∈ L3, (L4.filter (G.Adj v)).card + ∑ v ∈ L4, (L3.filter (G.Adj v)).card) +
      (∑ v ∈ L4, (L4.filter (G.Adj v)).card) := by
    have hstep : ∀ S : Finset V, ∑ v ∈ S, G.degree v =
        ∑ v ∈ S, (L0.filter (G.Adj v)).card + ∑ v ∈ S, (L1.filter (G.Adj v)).card +
        ∑ v ∈ S, (L2.filter (G.Adj v)).card + ∑ v ∈ S, (L3.filter (G.Adj v)).card +
        ∑ v ∈ S, (L4.filter (G.Adj v)).card := by
      intro S
      simp_rw [hdeg_eq, Finset.sum_add_distrib]
    conv_lhs => rw [show (Finset.univ : Finset V) = L0 ∪ (L1 ∪ (L2 ∪ (L3 ∪ L4))) from hpart]
    rw [Finset.sum_union (Finset.disjoint_union_right.mpr ⟨hd01,
          Finset.disjoint_union_right.mpr ⟨hd02, Finset.disjoint_union_right.mpr ⟨hd03, hd04⟩⟩⟩),
        Finset.sum_union (Finset.disjoint_union_right.mpr ⟨hd12,
          Finset.disjoint_union_right.mpr ⟨hd13, hd14⟩⟩),
        Finset.sum_union (Finset.disjoint_union_right.mpr ⟨hd23, hd24⟩),
        Finset.sum_union hd34,
        hstep L0, hstep L1, hstep L2, hstep L3, hstep L4]
    have z02 : ∑ v ∈ L0, (L2.filter (G.Adj v)).card = 0 := hzero (Or.inl (by omega))
    have z03 : ∑ v ∈ L0, (L3.filter (G.Adj v)).card = 0 := hzero (Or.inl (by omega))
    have z04 : ∑ v ∈ L0, (L4.filter (G.Adj v)).card = 0 := hzero (Or.inl (by omega))
    have z13 : ∑ v ∈ L1, (L3.filter (G.Adj v)).card = 0 := hzero (Or.inl (by omega))
    have z14 : ∑ v ∈ L1, (L4.filter (G.Adj v)).card = 0 := hzero (Or.inl (by omega))
    have z20 : ∑ v ∈ L2, (L0.filter (G.Adj v)).card = 0 := hzero (Or.inr (by omega))
    have z24 : ∑ v ∈ L2, (L4.filter (G.Adj v)).card = 0 := hzero (Or.inl (by omega))
    have z30 : ∑ v ∈ L3, (L0.filter (G.Adj v)).card = 0 := hzero (Or.inr (by omega))
    have z31 : ∑ v ∈ L3, (L1.filter (G.Adj v)).card = 0 := hzero (Or.inr (by omega))
    have z40 : ∑ v ∈ L4, (L0.filter (G.Adj v)).card = 0 := hzero (Or.inr (by omega))
    have z41 : ∑ v ∈ L4, (L1.filter (G.Adj v)).card = 0 := hzero (Or.inr (by omega))
    have z42 : ∑ v ∈ L4, (L2.filter (G.Adj v)).card = 0 := hzero (Or.inr (by omega))
    omega
  have hb01 := sum_deg_L0_L1 (G := G) v₀
  have hb1 := sum_deg_L1_le h4 v₀
  have hb12 := sum_deg_L1_L2 h4 v₀
  have hb2 := sum_deg_L2_le h4 h8 v₀
  have hb23 := sum_deg_L2_L3_le h4 h8 v₀
  have hb3 := sum_deg_L3_le h4 h8 v₀
  have hb34 := sum_deg_L3_L4_le h4 h8 v₀
  have hb4 := sum_deg_L4_le h4 h8 h16 v₀
  dsimp only [L0, L1, L2, L3, L4] at hcard hL0_card hsum_all
  omega

/--
Consequently, Erdős Problem #64 holds for every finite graph with minimum degree at least `20`
and radius at most `4` (which includes graphs of diameter up to `8`).
-/
theorem erdos_64.variants.minDegree_ge_twenty_rad_le_four :
    ∀ (V : Type*) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
        G.minDegree ≥ 20 → (∃ v₀ : V, ∀ v : V, G.edist v₀ v ≤ 4) →
        ∃ (k : ℕ) (v : V) (c : G.Walk v v),
            k ≥ 2 ∧ c.IsCycle ∧ c.length = 2^k := by
  intro V G _ _ hdeg hrad
  obtain ⟨v, c, hcyc, hlen⟩ :=
    erdos_64.variants.minDegree_ge_twenty_rad_le_four_four_eight_or_sixteen V G hdeg hrad
  rcases hlen with h4 | h8 | h16
  · exact ⟨2, v, c, le_rfl, hcyc, by simpa using h4⟩
  · exact ⟨3, v, c, by omega, hcyc, by simpa using h8⟩
  · exact ⟨4, v, c, by omega, hcyc, by simpa using h16⟩

/--
Every finite graph with minimum degree at least `20` and diameter at most `4`
contains a simple cycle of length `4`, `8`, or `16`.
-/
theorem erdos_64.variants.minDegree_ge_twenty_ediam_le_four_four_eight_or_sixteen :
    ∀ (V : Type*) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
        G.minDegree ≥ 20 → G.ediam ≤ 4 →
        ∃ (v : V) (c : G.Walk v v),
            c.IsCycle ∧ (c.length = 4 ∨ c.length = 8 ∨ c.length = 16) := by
  intro V G _ _ hdeg hdiam
  obtain ⟨v₀⟩ := nonempty_of_minDegree_pos (G := G) (by omega)
  exact erdos_64.variants.minDegree_ge_twenty_rad_le_four_four_eight_or_sixteen V G hdeg
    ⟨v₀, fun v => le_trans G.edist_le_ediam hdiam⟩

/--
Consequently, Erdős Problem #64 holds for every finite graph with minimum degree at least `20`
and diameter at most `4`.
-/
theorem erdos_64.variants.minDegree_ge_twenty_ediam_le_four :
    ∀ (V : Type*) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
        G.minDegree ≥ 20 → G.ediam ≤ 4 →
        ∃ (k : ℕ) (v : V) (c : G.Walk v v),
            k ≥ 2 ∧ c.IsCycle ∧ c.length = 2^k := by
  intro V G _ _ hdeg hdiam
  obtain ⟨v₀⟩ := nonempty_of_minDegree_pos (G := G) (by omega)
  exact erdos_64.variants.minDegree_ge_twenty_rad_le_four V G hdeg
    ⟨v₀, fun v => le_trans G.edist_le_ediam hdiam⟩

/--
Bonus Radius-3 World Record: every finite graph with minimum degree at least `12` and
radius at most `3` (allowing diameter up to `6`) contains a simple cycle of length `4` or `8`.
-/
theorem erdos_64.variants.minDegree_ge_twelve_rad_le_three_four_or_eight :
    ∀ (V : Type*) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
        G.minDegree ≥ 12 → (∃ v₀ : V, ∀ v : V, G.edist v₀ v ≤ 3) →
        ∃ (v : V) (c : G.Walk v v),
            c.IsCycle ∧ (c.length = 4 ∨ c.length = 8) :=
  fun _ _ _ _ hdeg hrad => rad_le_three_four_or_eight hdeg hrad

/--
Consequently, Erdős Problem #64 holds for every finite graph with minimum degree at least `12`
and radius at most `3` (allowing diameter up to `6`).
-/
theorem erdos_64.variants.minDegree_ge_twelve_rad_le_three :
    ∀ (V : Type*) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
        G.minDegree ≥ 12 → (∃ v₀ : V, ∀ v : V, G.edist v₀ v ≤ 3) →
        ∃ (k : ℕ) (v : V) (c : G.Walk v v),
            k ≥ 2 ∧ c.IsCycle ∧ c.length = 2^k := by
  intro V G _ _ hdeg hrad
  obtain ⟨v, c, hcyc, hlen⟩ := rad_le_three_four_or_eight hdeg hrad
  rcases hlen with h4 | h8
  · exact ⟨2, v, c, le_rfl, hcyc, by simpa using h4⟩
  · exact ⟨3, v, c, by omega, hcyc, by simpa using h8⟩

end Erdos64Diam4
