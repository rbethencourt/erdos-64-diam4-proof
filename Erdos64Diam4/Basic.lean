module

public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Basic Helpers for Erdős Problem #64 (Radius ≤ 4 / Diameter ≤ 4)

Provides:
- General `Fin n`-indexed cycle construction (`exists_cycle_of_fin`) and `NoC4`, `NoC8`, `NoC16`
- Generic degeneracy edge-sum bound (`sum_deg_le_of_degenerate`)
- Generic Max-Cut bipartition lemma (`exists_max_cut_bipartition`)
- Greedy path-of-length-6 extraction in `NoC4` graphs (`exists_path6_of_noC4_minDeg_ge_four`)
  and in `NoC4` bipartite graphs (`exists_bip_path6_of_noC4_minDeg_ge_three`)
-/

@[expose] public section

namespace Erdos64Diam4

variable {V : Type*} {G : SimpleGraph V}

/-! ### Cycle Absence Predicates and General Cycle Builder -/

/-- Absence of a 4-cycle stated directly on 4 vertices. -/
def NoC4 (G : SimpleGraph V) : Prop :=
  ∀ {a b c d : V}, a ≠ c → b ≠ d →
    G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a → False

/-- Absence of an 8-cycle stated directly on 8 pairwise distinct vertices. -/
def NoC8 (G : SimpleGraph V) : Prop :=
  ∀ {v0 v1 v2 v3 v4 v5 v6 v7 : V},
    [v0, v1, v2, v3, v4, v5, v6, v7].Nodup →
    G.Adj v0 v1 → G.Adj v1 v2 → G.Adj v2 v3 → G.Adj v3 v4 →
    G.Adj v4 v5 → G.Adj v5 v6 → G.Adj v6 v7 → G.Adj v7 v0 → False

/-- Absence of a 16-cycle stated directly on 16 pairwise distinct vertices. -/
def NoC16 (G : SimpleGraph V) : Prop :=
  ∀ (v : Fin 16 → V), Function.Injective v →
    (∀ i : Fin 16, G.Adj (v i) (v ⟨(i.val + 1) % 16, Nat.mod_lt _ (by omega)⟩)) → False

/-- Auxiliary walk builder from index `k` down to `n` along a cyclic sequence `v : Fin n → V`. -/
private def cycleWalkAux {n : ℕ} (hn : 0 < n) (v : Fin n → V)
    (hadj : ∀ i : Fin n, G.Adj (v i) (v ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩)) :
    (m k : ℕ) → (hmk : k + m = n) → G.Walk (v ⟨k % n, Nat.mod_lt _ hn⟩) (v ⟨0 % n, Nat.mod_lt _ hn⟩)
  | 0, k, hmk =>
    SimpleGraph.Walk.nil.copy (by congr 1; ext; simp [show k = n by omega]) rfl
  | m + 1, k, hmk =>
    have hlt : k < n := by omega
    have h1 : G.Adj (v ⟨k % n, Nat.mod_lt _ hn⟩) (v ⟨(k + 1) % n, Nat.mod_lt _ hn⟩) := by
      have hkmod : k % n = k := Nat.mod_eq_of_lt hlt
      simpa [hkmod] using hadj ⟨k, hlt⟩
    .cons h1 (cycleWalkAux hn v hadj m (k + 1) (by omega))

private lemma cycleWalkAux_length {n : ℕ} (hn : 0 < n) (v : Fin n → V)
    (hadj : ∀ i : Fin n, G.Adj (v i) (v ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩)) :
    ∀ (m k : ℕ) (hmk : k + m = n), (cycleWalkAux hn v hadj m k hmk).length = m
  | 0, k, hmk => by
    unfold cycleWalkAux
    rw [SimpleGraph.Walk.length_copy]; rfl
  | m + 1, k, hmk => by
    simp only [cycleWalkAux, SimpleGraph.Walk.length_cons]
    rw [cycleWalkAux_length hn v hadj m (k + 1) (by omega)]

private lemma cycleWalkAux_support_tail {n : ℕ} (hn : 0 < n) (v : Fin n → V)
    (hadj : ∀ i : Fin n, G.Adj (v i) (v ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩)) :
    ∀ (m k : ℕ) (hmk : k + m = n),
      (cycleWalkAux hn v hadj m k hmk).support.tail =
        (List.range m).map (fun j => v ⟨(k + 1 + j) % n, Nat.mod_lt _ hn⟩)
  | 0, k, hmk => by
    unfold cycleWalkAux
    rw [SimpleGraph.Walk.support_copy]; rfl
  | m + 1, k, hmk => by
    simp only [cycleWalkAux, SimpleGraph.Walk.support_cons, List.tail_cons]
    have hrec := cycleWalkAux_support_tail hn v hadj m (k + 1) (by omega)
    rw [← SimpleGraph.Walk.cons_tail_support, hrec, List.range_succ_eq_map,
      List.map_cons, List.map_map]
    simp only [Nat.add_zero, List.cons.injEq, true_and]
    apply List.map_congr_left
    intro j _
    simp only [Function.comp_apply]
    congr 1; ext; dsimp; congr 1; omega

private lemma cycleWalkAux_edges {n : ℕ} (hn : 0 < n) (v : Fin n → V)
    (hadj : ∀ i : Fin n, G.Adj (v i) (v ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩)) :
    ∀ (m k : ℕ) (hmk : k + m = n),
      (cycleWalkAux hn v hadj m k hmk).edges =
        (List.range m).map (fun j =>
          s(v ⟨(k + j) % n, Nat.mod_lt _ hn⟩, v ⟨(k + j + 1) % n, Nat.mod_lt _ hn⟩))
  | 0, k, hmk => by
    unfold cycleWalkAux
    rw [SimpleGraph.Walk.edges_copy]; rfl
  | m + 1, k, hmk => by
    simp only [cycleWalkAux, SimpleGraph.Walk.edges_cons]
    rw [cycleWalkAux_edges hn v hadj m (k + 1) (by omega), List.range_succ_eq_map,
      List.map_cons, List.map_map]
    simp only [Nat.add_zero, List.cons.injEq, true_and]
    apply List.map_congr_left
    intro j _
    simp only [Function.comp_apply]
    congr 1
    · congr 1; ext; dsimp; congr 1; omega
    · congr 1; ext; dsimp; congr 1; omega

/-- General cycle construction from an injective `Fin n → V` with cyclic adjacency (`n ≥ 3`). -/
theorem exists_cycle_of_fin {n : ℕ} (hn3 : 3 ≤ n) (v : Fin n → V)
    (hinj : Function.Injective v)
    (hadj : ∀ i : Fin n, G.Adj (v i) (v ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩)) :
    ∃ (u : V) (w : G.Walk u u), w.IsCycle ∧ w.length = n := by
  have hn : 0 < n := by omega
  let w : G.Walk (v ⟨0 % n, Nat.mod_lt _ hn⟩) (v ⟨0 % n, Nat.mod_lt _ hn⟩) :=
    cycleWalkAux hn v hadj n 0 (by omega)
  have hw_len : w.length = n := cycleWalkAux_length hn v hadj n 0 (by omega)
  refine ⟨v ⟨0 % n, Nat.mod_lt _ hn⟩, w, ?_, hw_len⟩
  rw [SimpleGraph.Walk.isCycle_def]
  refine ⟨?_, ?_, ?_⟩
  · -- IsTrail: edges.Nodup
    rw [SimpleGraph.Walk.isTrail_def]
    have hw_edges : w.edges = (List.range n).map (fun j =>
        s(v ⟨j % n, Nat.mod_lt _ hn⟩, v ⟨(j + 1) % n, Nat.mod_lt _ hn⟩)) := by
      simpa [w] using cycleWalkAux_edges hn v hadj n 0 (by omega)
    rw [hw_edges, List.nodup_map_iff_inj_on List.nodup_range]
    intro a ha b hb hab
    simp only [List.mem_range] at ha hb
    rw [Sym2.eq_iff] at hab
    rcases hab with ⟨h1, _⟩ | ⟨h1, h2⟩
    · have hval := congrArg Fin.val (hinj h1)
      simp only [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hval
      exact hval
    · have h1v := congrArg Fin.val (hinj h1)
      have h2v := congrArg Fin.val (hinj h2)
      simp only [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h1v h2v
      by_cases ha1 : a + 1 < n
      · rw [Nat.mod_eq_of_lt ha1] at h2v
        by_cases hb1 : b + 1 < n
        · rw [Nat.mod_eq_of_lt hb1] at h1v; omega
        · have hb_eq : b + 1 = n := by omega
          rw [hb_eq, Nat.mod_self] at h1v; omega
      · have ha_eq : a + 1 = n := by omega
        rw [ha_eq, Nat.mod_self] at h2v
        by_cases hb1 : b + 1 < n
        · rw [Nat.mod_eq_of_lt hb1] at h1v; omega
        · have hb_eq : b + 1 = n := by omega
          rw [hb_eq, Nat.mod_self] at h1v; omega
  · -- w ≠ nil
    intro hnil
    rw [hnil] at hw_len
    simp at hw_len
    omega
  · -- w.support.tail.Nodup
    have hw_tail : w.support.tail =
        (List.range n).map (fun j => v ⟨(1 + j) % n, Nat.mod_lt _ hn⟩) := by
      simpa [w] using cycleWalkAux_support_tail hn v hadj n 0 (by omega)
    rw [hw_tail, List.nodup_map_iff_inj_on List.nodup_range]
    intro a ha b hb hab
    simp only [List.mem_range] at ha hb
    have hval := congrArg Fin.val (hinj hab)
    dsimp only at hval
    by_cases ha1 : 1 + a < n
    · rw [Nat.mod_eq_of_lt ha1] at hval
      by_cases hb1 : 1 + b < n
      · rw [Nat.mod_eq_of_lt hb1] at hval; omega
      · have hb_eq : 1 + b = n := by omega
        rw [hb_eq, Nat.mod_self] at hval; omega
    · have ha_eq : 1 + a = n := by omega
      rw [ha_eq, Nat.mod_self] at hval
      by_cases hb1 : 1 + b < n
      · rw [Nat.mod_eq_of_lt hb1] at hval; omega
      · have hb_eq : 1 + b = n := by omega
        omega

/-- Constructing a 4-cycle walk from 4 distinct adjacent vertices. -/
theorem exists_cycle4_of_vertices {a b c d : V}
    (hac : a ≠ c) (hbd : b ≠ d)
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hda : G.Adj d a) :
    ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 4 := by
  have hab_ne : a ≠ b := hab.ne
  have hbc_ne : b ≠ c := hbc.ne
  have hcd_ne : c ≠ d := hcd.ne
  have hda_ne : d ≠ a := hda.ne
  refine ⟨a, .cons hab (.cons hbc (.cons hcd (.cons hda .nil))), ?_, rfl⟩
  rw [SimpleGraph.Walk.isCycle_def]
  refine ⟨?_, by simp, ?_⟩
  · rw [SimpleGraph.Walk.isTrail_def]
    simp only [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil, List.nodup_cons,
      List.mem_cons, List.not_mem_nil, or_false, not_or, Sym2.eq_iff, List.nodup_nil, and_true]
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> tauto
  · simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.tail_cons,
      List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
      not_false_eq_true, and_true]
    exact ⟨⟨hbc_ne, hbd, hab_ne.symm⟩, ⟨hcd_ne, hac.symm⟩, hda_ne⟩

/-- Constructing an 8-cycle walk from 8 pairwise distinct adjacent vertices. -/
theorem exists_cycle8_of_vertices {v0 v1 v2 v3 v4 v5 v6 v7 : V}
    (hnd : [v0, v1, v2, v3, v4, v5, v6, v7].Nodup)
    (h01 : G.Adj v0 v1) (h12 : G.Adj v1 v2) (h23 : G.Adj v2 v3) (h34 : G.Adj v3 v4)
    (h45 : G.Adj v4 v5) (h56 : G.Adj v5 v6) (h67 : G.Adj v6 v7) (h70 : G.Adj v7 v0) :
    ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 8 := by
  refine ⟨v0, .cons h01 (.cons h12 (.cons h23 (.cons h34
    (.cons h45 (.cons h56 (.cons h67 (.cons h70 .nil))))))), ?_, rfl⟩
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true] at hnd
  rcases hnd with ⟨⟨h01n, h02n, h03n, h04n, h05n, h06n, h07n⟩,
    ⟨h12n, h13n, h14n, h15n, h16n, h17n⟩,
    ⟨h23n, h24n, h25n, h26n, h27n⟩,
    ⟨h34n, h35n, h36n, h37n⟩,
    ⟨h45n, h46n, h47n⟩,
    ⟨h56n, h57n⟩, h67n⟩
  rw [SimpleGraph.Walk.isCycle_def]
  refine ⟨?_, by simp, ?_⟩
  · rw [SimpleGraph.Walk.isTrail_def]
    simp only [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil, List.nodup_cons,
      List.mem_cons, List.not_mem_nil, or_false, not_or, Sym2.eq_iff, List.nodup_nil,
      not_false_eq_true, and_true]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
            ⟨?_, ?_, ?_, ?_, ?_, ?_⟩,
            ⟨?_, ?_, ?_, ?_, ?_⟩,
            ⟨?_, ?_, ?_, ?_⟩,
            ⟨?_, ?_, ?_⟩,
            ⟨?_, ?_⟩, ?_⟩ <;> tauto
  · simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.tail_cons,
      List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
      not_false_eq_true, and_true]
    exact ⟨⟨h12n, h13n, h14n, h15n, h16n, h17n, Ne.symm h01n⟩,
           ⟨h23n, h24n, h25n, h26n, h27n, Ne.symm h02n⟩,
           ⟨h34n, h35n, h36n, h37n, Ne.symm h03n⟩,
           ⟨h45n, h46n, h47n, Ne.symm h04n⟩,
           ⟨h56n, h57n, Ne.symm h05n⟩,
           ⟨h67n, Ne.symm h06n⟩, Ne.symm h07n⟩

theorem noC4_of_no_4_8_16
    (h : ¬ ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ (c.length = 4 ∨ c.length = 8 ∨ c.length = 16)) :
    NoC4 G := by
  intro a b c d hac hbd hab hbc hcd hda
  obtain ⟨v, w, hcyc, hlen⟩ := exists_cycle4_of_vertices hac hbd hab hbc hcd hda
  exact h ⟨v, w, hcyc, Or.inl hlen⟩

theorem noC8_of_no_4_8_16
    (h : ¬ ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ (c.length = 4 ∨ c.length = 8 ∨ c.length = 16)) :
    NoC8 G := by
  intro v0 v1 v2 v3 v4 v5 v6 v7 hnd h01 h12 h23 h34 h45 h56 h67 h70
  obtain ⟨v, w, hcyc, hlen⟩ :=
    exists_cycle8_of_vertices hnd h01 h12 h23 h34 h45 h56 h67 h70
  exact h ⟨v, w, hcyc, Or.inr (Or.inl hlen)⟩

theorem noC16_of_no_4_8_16
    (h : ¬ ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ (c.length = 4 ∨ c.length = 8 ∨ c.length = 16)) :
    NoC16 G := by
  intro f hinj hadj
  obtain ⟨v, w, hcyc, hlen⟩ := exists_cycle_of_fin (by omega) f hinj hadj
  exact h ⟨v, w, hcyc, Or.inr (Or.inr hlen)⟩

theorem noC4_of_no_4_8
    (h : ¬ ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ (c.length = 4 ∨ c.length = 8)) :
    NoC4 G := by
  intro a b c d hac hbd hab hbc hcd hda
  obtain ⟨v, w, hcyc, hlen⟩ := exists_cycle4_of_vertices hac hbd hab hbc hcd hda
  exact h ⟨v, w, hcyc, Or.inl hlen⟩

theorem noC8_of_no_4_8
    (h : ¬ ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ (c.length = 4 ∨ c.length = 8)) :
    NoC8 G := by
  intro v0 v1 v2 v3 v4 v5 v6 v7 hnd h01 h12 h23 h34 h45 h56 h67 h70
  obtain ⟨v, w, hcyc, hlen⟩ :=
    exists_cycle8_of_vertices hnd h01 h12 h23 h34 h45 h56 h67 h70
  exact h ⟨v, w, hcyc, Or.inr hlen⟩

/-- From `G.minDegree ≥ 1`, the vertex type is nonempty. -/
theorem nonempty_of_minDegree_pos [Fintype V] [DecidableRel G.Adj]
    (hdeg : G.minDegree ≥ 1) : Nonempty V := by
  by_contra hne
  have : IsEmpty V := not_nonempty_iff.mp hne
  have h0 : G.minDegree = 0 := G.minDegree_of_subsingleton
  omega

/-! ### Degeneracy → Degree-Sum Bound -/

/--
Generic degeneracy bound: if `R` is a symmetric irreflexive relation on `V` and every nonempty
subset `T ⊆ S` contains a vertex with at most `k` `R`-neighbors in `T`, then the sum of
internal `R`-degrees over `S` is at most `2 * k * S.card`.
-/
theorem sum_deg_le_of_degenerate [DecidableEq V] (R : V → V → Prop) [DecidableRel R]
    (hsym : ∀ u v, R u v → R v u) (hirr : ∀ u, ¬ R u u)
    (k : ℕ) (S : Finset V)
    (hdeg : ∀ T : Finset V, T ⊆ S → T.Nonempty →
      ∃ v ∈ T, (T.filter (fun u => R v u)).card ≤ k) :
    ∑ v ∈ S, (S.filter (fun u => R v u)).card ≤ 2 * k * S.card := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | h n ih =>
    rcases S.eq_empty_or_nonempty with rfl | hne
    · simp
    · obtain ⟨v, hvS, hvdeg⟩ := hdeg S (Finset.Subset.refl S) hne
      let S' := S.erase v
      have hcard' : S'.card = n - 1 := by
        rw [Finset.card_erase_of_mem hvS, hn]
      have hlt : S'.card < n := by
        have hpos : 0 < S.card := Finset.card_pos.mpr hne
        omega
      have hih : ∑ x ∈ S', (S'.filter (fun u => R x u)).card ≤ 2 * k * S'.card :=
        ih S'.card hlt S' (fun T hT hTne => hdeg T (hT.trans (Finset.erase_subset v S)) hTne) rfl
      rw [← Finset.add_sum_erase _ _ hvS]
      have hsplit : ∑ x ∈ S', (S.filter (fun u => R x u)).card =
          ∑ x ∈ S', (S'.filter (fun u => R x u)).card +
          ∑ x ∈ S', if R x v then 1 else 0 := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro x _
        have hfilt : S.filter (fun u => R x u) =
            if R x v then insert v (S'.filter (fun u => R x u))
            else S'.filter (fun u => R x u) := by
          split_ifs with hxv
          · ext u
            simp only [Finset.mem_filter, Finset.mem_insert, S', Finset.mem_erase]
            constructor
            · rintro ⟨huS, hxu⟩
              by_cases huv : u = v
              · exact Or.inl huv
              · exact Or.inr ⟨⟨huv, huS⟩, hxu⟩
            · rintro (rfl | ⟨⟨_, huS⟩, hxu⟩)
              · exact ⟨hvS, hxv⟩
              · exact ⟨huS, hxu⟩
          · ext u
            simp only [Finset.mem_filter, S', Finset.mem_erase]
            constructor
            · rintro ⟨huS, hxu⟩
              refine ⟨⟨?_, huS⟩, hxu⟩
              rintro rfl; exact hxv hxu
            · rintro ⟨⟨_, huS⟩, hxu⟩
              exact ⟨huS, hxu⟩
        rw [hfilt]
        split_ifs with hxv
        · rw [Finset.card_insert_of_notMem]
          · simp [S']
        · simp
      have hsym_count : ∑ x ∈ S', (if R x v then 1 else 0) =
          (S.filter (fun u => R v u)).card := by
        rw [← Finset.card_filter]
        congr 1
        ext u
        simp only [Finset.mem_filter, S', Finset.mem_erase]
        constructor
        · rintro ⟨⟨_, huS⟩, huv⟩
          exact ⟨huS, hsym u v huv⟩
        · rintro ⟨huS, hvu⟩
          refine ⟨⟨?_, huS⟩, hsym v u hvu⟩
          rintro rfl; exact hirr u hvu
      rw [hsplit, hsym_count]
      have hpos : 1 ≤ n := by rw [← hn]; exact Finset.card_pos.mpr hne
      have hmul : 2 * k * (n - 1) + 2 * k = 2 * k * n := by
        cases n with
        | zero => omega
        | succ m => simp [Nat.mul_succ]
      rw [hcard'] at hih
      omega

/-! ### Generic Max-Cut Bipartition Lemma -/

/--
Max-Cut lemma: for any symmetric irreflexive relation `R` on `S : Finset V`, there exists
a subset `A ⊆ S` such that the bipartite cut relation
`R_cut u v := R u v ∧ ((u ∈ A ∧ v ∉ A) ∨ (u ∉ A ∧ v ∈ A))`
retains at least half the total internal degree sum of `R` on `S`.
-/
theorem exists_max_cut_bipartition [DecidableEq V] (R : V → V → Prop) [DecidableRel R]
    (hsym : ∀ u v, R u v → R v u) (hirr : ∀ u, ¬ R u u)
    (S : Finset V) :
    ∃ A : Finset V, A ⊆ S ∧
      ∑ v ∈ S, (S.filter (fun u => R v u)).card ≤
        2 * ∑ v ∈ S, (S.filter (fun u => R v u ∧ ((v ∈ A ∧ u ∉ A) ∨ (v ∉ A ∧ u ∈ A)))).card := by
  let cutScore (A : Finset V) : ℕ :=
    ∑ v ∈ S, (S.filter (fun u => R v u ∧ ((v ∈ A ∧ u ∉ A) ∨ (v ∉ A ∧ u ∈ A)))).card
  have hpow_ne : S.powerset.Nonempty := ⟨∅, Finset.empty_mem_powerset S⟩
  obtain ⟨A, hApow, hAmax⟩ := Finset.exists_max_image S.powerset cutScore hpow_ne
  have hAsub : A ⊆ S := Finset.mem_powerset.mp hApow
  refine ⟨A, hAsub, ?_⟩
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro v hvS
  let degSame := (S.filter (fun u => R v u ∧ ((v ∈ A ∧ u ∈ A) ∨ (v ∉ A ∧ u ∉ A)))).card
  let degDiff := (S.filter (fun u => R v u ∧ ((v ∈ A ∧ u ∉ A) ∨ (v ∉ A ∧ u ∈ A)))).card
  have htot : (S.filter (fun u => R v u)).card = degSame + degDiff := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext u
      simp only [Finset.mem_union, Finset.mem_filter]
      by_cases hv : v ∈ A <;> by_cases hu : u ∈ A <;> simp [hv, hu]
    · rw [Finset.disjoint_left]
      intro u h1 h2
      simp only [Finset.mem_filter] at h1 h2
      by_cases hv : v ∈ A <;> by_cases hu : u ∈ A <;> simp [hv, hu] at h1 h2
  suffices hle : degSame ≤ degDiff by omega
  obtain ⟨A', hA'pow, hmemA'_v, hmemA'_ne⟩ :
      ∃ A' ∈ S.powerset, (v ∈ A' ↔ v ∉ A) ∧ (∀ u, u ≠ v → (u ∈ A' ↔ u ∈ A)) := by
    by_cases hv : v ∈ A
    · refine ⟨A.erase v, Finset.mem_powerset.mpr ((Finset.erase_subset v A).trans hAsub), ?_, ?_⟩
      · simp [hv]
      · intro u huv; simp [Finset.mem_erase, huv]
    · refine ⟨insert v A, Finset.mem_powerset.mpr (Finset.insert_subset_iff.mpr ⟨hvS, hAsub⟩), ?_, ?_⟩
      · simp [hv]
      · intro u huv; simp [Finset.mem_insert, huv]
  have hle_score : cutScore A' ≤ cutScore A := hAmax A' hA'pow
  have hterm_v :
      (S.filter (fun u => R v u ∧ ((v ∈ A' ∧ u ∉ A') ∨ (v ∉ A' ∧ u ∈ A')))).card = degSame := by
    congr 1
    ext u
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨huS, hvu, hside⟩
      have huv : u ≠ v := fun h => hirr v (h ▸ hvu)
      rw [hmemA'_v, hmemA'_ne u huv] at hside
      exact ⟨huS, hvu, by tauto⟩
    · rintro ⟨huS, hvu, hside⟩
      have huv : u ≠ v := fun h => hirr v (h ▸ hvu)
      refine ⟨huS, hvu, ?_⟩
      rw [hmemA'_v, hmemA'_ne u huv]
      tauto
  have hsum_erase :
      ∑ x ∈ S.erase v,
        ((S.filter (fun u => R x u ∧ ((x ∈ A' ∧ u ∉ A') ∨ (x ∉ A' ∧ u ∈ A')))).card +
          if R x v ∧ ((x ∈ A ∧ v ∉ A) ∨ (x ∉ A ∧ v ∈ A)) then 1 else 0) =
      ∑ x ∈ S.erase v,
        ((S.filter (fun u => R x u ∧ ((x ∈ A ∧ u ∉ A) ∨ (x ∉ A ∧ u ∈ A)))).card +
          if R x v ∧ ((x ∈ A ∧ v ∈ A) ∨ (x ∉ A ∧ v ∉ A)) then 1 else 0) := by
    apply Finset.sum_congr rfl
    intro x hx
    have hxv : x ≠ v := (Finset.mem_erase.mp hx).1
    let cA' := S.filter (fun u => R x u ∧ ((x ∈ A' ∧ u ∉ A') ∨ (x ∉ A' ∧ u ∈ A')))
    let cA := S.filter (fun u => R x u ∧ ((x ∈ A ∧ u ∉ A) ∨ (x ∉ A ∧ u ∈ A)))
    have hdiff_ne : ∀ u, u ≠ v → (u ∈ cA' ↔ u ∈ cA) := by
      intro u huv
      dsimp only [cA', cA]
      rw [Finset.mem_filter, Finset.mem_filter, hmemA'_ne x hxv, hmemA'_ne u huv]
    have hbase : (cA'.erase v).card = (cA.erase v).card := by
      congr 1
      ext u
      rw [Finset.mem_erase, Finset.mem_erase]
      constructor
      · rintro ⟨huv, hu⟩; exact ⟨huv, (hdiff_ne u huv).mp hu⟩
      · rintro ⟨huv, hu⟩; exact ⟨huv, (hdiff_ne u huv).mpr hu⟩
    have hv_in_A' : v ∈ cA' ↔ R x v ∧ ((x ∈ A ∧ v ∈ A) ∨ (x ∉ A ∧ v ∉ A)) := by
      dsimp only [cA']
      rw [Finset.mem_filter, hmemA'_ne x hxv, hmemA'_v]
      exact ⟨fun ⟨_, h1, h2⟩ => ⟨h1, by tauto⟩, fun ⟨h1, h2⟩ => ⟨hvS, h1, by tauto⟩⟩
    have hv_in_A : v ∈ cA ↔ R x v ∧ ((x ∈ A ∧ v ∉ A) ∨ (x ∉ A ∧ v ∈ A)) := by
      dsimp only [cA]
      rw [Finset.mem_filter]
      exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hvS, h⟩⟩
    have hc1 : cA'.card = (cA'.erase v).card + if v ∈ cA' then 1 else 0 := by
      split_ifs with h
      · rw [Finset.card_erase_add_one h]
      · rw [Finset.erase_eq_of_notMem h, add_zero]
    have hc2 : cA.card = (cA.erase v).card + if v ∈ cA then 1 else 0 := by
      split_ifs with h
      · rw [Finset.card_erase_add_one h]
      · rw [Finset.erase_eq_of_notMem h, add_zero]
    have hiff1 : (if v ∈ cA' then 1 else 0) =
        if R x v ∧ ((x ∈ A ∧ v ∈ A) ∨ (x ∉ A ∧ v ∉ A)) then 1 else 0 := by
      simp [hv_in_A']
    have hiff2 : (if v ∈ cA then 1 else 0) =
        if R x v ∧ ((x ∈ A ∧ v ∉ A) ∨ (x ∉ A ∧ v ∈ A)) then 1 else 0 := by
      simp [hv_in_A]
    calc cA'.card + (if R x v ∧ ((x ∈ A ∧ v ∉ A) ∨ (x ∉ A ∧ v ∈ A)) then 1 else 0)
        = (cA'.erase v).card + (if v ∈ cA' then 1 else 0) + (if v ∈ cA then 1 else 0) := by
          rw [hc1, hiff2]
      _ = (cA.erase v).card + (if v ∈ cA then 1 else 0) + (if v ∈ cA' then 1 else 0) := by
          rw [hbase]; omega
      _ = cA.card + (if R x v ∧ ((x ∈ A ∧ v ∈ A) ∨ (x ∉ A ∧ v ∉ A)) then 1 else 0) := by
          rw [← hc2, hiff1]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum_erase
  have hcnt_diff : ∑ x ∈ S.erase v, (if R x v ∧ ((x ∈ A ∧ v ∉ A) ∨ (x ∉ A ∧ v ∈ A)) then 1 else 0) = degDiff := by
    rw [← Finset.card_filter]
    congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨⟨_, hxS⟩, hxv, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · exact ⟨hxS, hsym x v hxv, Or.inr ⟨h2, h1⟩⟩
      · exact ⟨hxS, hsym x v hxv, Or.inl ⟨h2, h1⟩⟩
    · rintro ⟨hxS, hvx, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · exact ⟨⟨fun h => hirr v (h ▸ hvx), hxS⟩, hsym v x hvx, Or.inr ⟨h2, h1⟩⟩
      · exact ⟨⟨fun h => hirr v (h ▸ hvx), hxS⟩, hsym v x hvx, Or.inl ⟨h2, h1⟩⟩
  have hcnt_same : ∑ x ∈ S.erase v, (if R x v ∧ ((x ∈ A ∧ v ∈ A) ∨ (x ∉ A ∧ v ∉ A)) then 1 else 0) = degSame := by
    rw [← Finset.card_filter]
    congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨⟨_, hxS⟩, hxv, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · exact ⟨hxS, hsym x v hxv, Or.inl ⟨h2, h1⟩⟩
      · exact ⟨hxS, hsym x v hxv, Or.inr ⟨h2, h1⟩⟩
    · rintro ⟨hxS, hvx, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · exact ⟨⟨fun h => hirr v (h ▸ hvx), hxS⟩, hsym v x hvx, Or.inl ⟨h2, h1⟩⟩
      · exact ⟨⟨fun h => hirr v (h ▸ hvx), hxS⟩, hsym v x hvx, Or.inr ⟨h2, h1⟩⟩
  have hscoreA' : cutScore A' =
      degSame + ∑ x ∈ S.erase v,
        (S.filter (fun u => R x u ∧ ((x ∈ A' ∧ u ∉ A') ∨ (x ∉ A' ∧ u ∈ A')))).card := by
    dsimp [cutScore]
    rw [← Finset.add_sum_erase _ _ hvS, hterm_v]
  have hscoreA : cutScore A =
      degDiff + ∑ x ∈ S.erase v,
        (S.filter (fun u => R x u ∧ ((x ∈ A ∧ u ∉ A) ∨ (x ∉ A ∧ u ∈ A)))).card := by
    dsimp [cutScore]
    rw [← Finset.add_sum_erase _ _ hvS]
  rw [hcnt_diff, hcnt_same] at hsum_erase
  have h2 : degSame + degSame ≤ degDiff + degDiff := by
    have hle1 : cutScore A' + degDiff ≤ cutScore A + degDiff := Nat.add_le_add_right hle_score degDiff
    rw [hscoreA', hscoreA] at hle1
    have hre1 : degSame + (∑ x ∈ S.erase v,
        (S.filter (fun u => R x u ∧ ((x ∈ A' ∧ u ∉ A') ∨ (x ∉ A' ∧ u ∈ A')))).card + degDiff) =
      degSame + (∑ x ∈ S.erase v,
        (S.filter (fun u => R x u ∧ ((x ∈ A ∧ u ∉ A) ∨ (x ∉ A ∧ u ∈ A)))).card + degSame) := by
      rw [hsum_erase]
    omega
  omega

/-! ### Greedy Path-of-Length-6 Extractors in `NoC4` Graphs -/

/-- Pick an element of a `Finset` avoiding a forbidden `Finset` of smaller cardinality. -/
theorem exists_mem_sdiff_of_card_lt [DecidableEq V] {A B : Finset V} (h : B.card < A.card) :
    ∃ x ∈ A, x ∉ B := by
  have hne : (A \ B).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : A ⊆ B := Finset.sdiff_eq_empty_iff_subset.mp hemp
    have hle : A.card ≤ B.card := Finset.card_le_card hsub
    omega
  obtain ⟨x, hx⟩ := hne
  exact ⟨x, (Finset.mem_sdiff.mp hx).1, (Finset.mem_sdiff.mp hx).2⟩

/--
In a `NoC4` graph, any nonempty vertex subset `T` with internal minimum degree ≥ 4
contains a simple path of length 6 (`x0 - x1 - x2 - x3 - x4 - x5 - x6`).
-/
theorem exists_path6_of_noC4_minDeg_ge_four [DecidableEq V] [DecidableRel G.Adj]
    (h4 : NoC4 G) {T : Finset V} (hne : T.Nonempty)
    (hmin : ∀ v ∈ T, 4 ≤ (T.filter (G.Adj v)).card) :
    ∃ x0 x1 x2 x3 x4 x5 x6 : V,
      x0 ∈ T ∧ x1 ∈ T ∧ x2 ∈ T ∧ x3 ∈ T ∧ x4 ∈ T ∧ x5 ∈ T ∧ x6 ∈ T ∧
      [x0, x1, x2, x3, x4, x5, x6].Nodup ∧
      G.Adj x0 x1 ∧ G.Adj x1 x2 ∧ G.Adj x2 x3 ∧ G.Adj x3 x4 ∧ G.Adj x4 x5 ∧ G.Adj x5 x6 := by
  obtain ⟨x0, hx0⟩ := hne
  have hx1_ex : ∃ x1 ∈ T.filter (G.Adj x0), x1 ∉ (∅ : Finset V) :=
    exists_mem_sdiff_of_card_lt (by have := hmin x0 hx0; rw [Finset.card_empty]; omega)
  obtain ⟨x1, hx1f, _⟩ := hx1_ex
  have hx1 : x1 ∈ T := (Finset.mem_filter.mp hx1f).1
  have h01 : G.Adj x0 x1 := (Finset.mem_filter.mp hx1f).2
  obtain ⟨x2, hx2f, hx2_n⟩ := exists_mem_sdiff_of_card_lt (B := {x0}) (A := T.filter (G.Adj x1))
    (by have := hmin x1 hx1; simp only [Finset.card_singleton]; omega)
  have hx2 : x2 ∈ T := (Finset.mem_filter.mp hx2f).1
  have h12 : G.Adj x1 x2 := (Finset.mem_filter.mp hx2f).2
  have h20 : x2 ≠ x0 := by simpa using hx2_n
  obtain ⟨x3, hx3f, hx3_n⟩ := exists_mem_sdiff_of_card_lt (B := {x0, x1}) (A := T.filter (G.Adj x2))
    (by have := hmin x2 hx2; have hle : ({x0, x1} : Finset V).card ≤ 2 := Finset.card_le_two; omega)
  have hx3 : x3 ∈ T := (Finset.mem_filter.mp hx3f).1
  have h23 : G.Adj x2 x3 := (Finset.mem_filter.mp hx3f).2
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or, ← ne_eq] at hx3_n
  obtain ⟨h30, h31⟩ := hx3_n
  obtain ⟨x4, hx4f, hx4_n⟩ := exists_mem_sdiff_of_card_lt (B := {x0, x1, x2}) (A := T.filter (G.Adj x3))
    (by
      have := hmin x3 hx3
      have hle : ({x0, x1, x2} : Finset V).card ≤ 3 := Finset.card_le_three
      omega)
  have hx4 : x4 ∈ T := (Finset.mem_filter.mp hx4f).1
  have h34 : G.Adj x3 x4 := (Finset.mem_filter.mp hx4f).2
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or, ← ne_eq] at hx4_n
  obtain ⟨h40, h41, h42⟩ := hx4_n
  obtain ⟨x5, hx5f, hx5_n⟩ := exists_mem_sdiff_of_card_lt (B := {x0, x2, x3}) (A := T.filter (G.Adj x4))
    (by
      have := hmin x4 hx4
      have hle : ({x0, x2, x3} : Finset V).card ≤ 3 := Finset.card_le_three
      omega)
  have hx5 : x5 ∈ T := (Finset.mem_filter.mp hx5f).1
  have h45 : G.Adj x4 x5 := (Finset.mem_filter.mp hx5f).2
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or, ← ne_eq] at hx5_n
  obtain ⟨h50, h52, h53⟩ := hx5_n
  have h51 : x5 ≠ x1 := fun h => by
    subst h
    exact h4 h31.symm h42.symm h12 h23 h34 h45
  have hx5_n2 : ¬ G.Adj x5 x2 := fun h => h4 h42.symm h53.symm h23 h34 h45 h
  have hx5_n13 : ¬ (G.Adj x5 x1 ∧ G.Adj x5 x3) := fun ⟨h51a, h53a⟩ =>
    h4 h31.symm h52.symm h12 h23 h53a.symm h51a
  let F5 : Finset V := (T.filter (G.Adj x5)) ∩ {x0, x1, x2, x3, x4}
  have hF5_card : F5.card ≤ 3 := by
    by_cases h51a : G.Adj x5 x1
    · have h53na : ¬ G.Adj x5 x3 := fun h => hx5_n13 ⟨h51a, h⟩
      have hsub : F5 ⊆ {x0, x1, x4} := by
        intro u hu
        simp only [F5, Finset.mem_inter, Finset.mem_filter, Finset.mem_insert,
          Finset.mem_singleton] at hu ⊢
        rcases hu with ⟨⟨_, h5u⟩, rfl | rfl | rfl | rfl | rfl⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact absurd h5u hx5_n2
        · exact absurd h5u h53na
        · exact Or.inr (Or.inr rfl)
      exact le_trans (Finset.card_le_card hsub) Finset.card_le_three
    · have hsub : F5 ⊆ {x0, x3, x4} := by
        intro u hu
        simp only [F5, Finset.mem_inter, Finset.mem_filter, Finset.mem_insert,
          Finset.mem_singleton] at hu ⊢
        rcases hu with ⟨⟨_, h5u⟩, rfl | rfl | rfl | rfl | rfl⟩
        · exact Or.inl rfl
        · exact absurd h5u h51a
        · exact absurd h5u hx5_n2
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      exact le_trans (Finset.card_le_card hsub) Finset.card_le_three
  obtain ⟨x6, hx6f, hx6_n⟩ := exists_mem_sdiff_of_card_lt (B := F5) (A := T.filter (G.Adj x5))
    (by have := hmin x5 hx5; omega)
  have hx6 : x6 ∈ T := (Finset.mem_filter.mp hx6f).1
  have h56 : G.Adj x5 x6 := (Finset.mem_filter.mp hx6f).2
  have hx6_notin : x6 ∉ ({x0, x1, x2, x3, x4} : Finset V) := fun hm =>
    hx6_n (Finset.mem_inter.mpr ⟨hx6f, hm⟩)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or, ← ne_eq] at hx6_notin
  obtain ⟨h60, h61, h62, h63, h64⟩ := hx6_notin
  refine ⟨x0, x1, x2, x3, x4, x5, x6, hx0, hx1, hx2, hx3, hx4, hx5, hx6, ?_,
    h01, h12, h23, h34, h45, h56⟩
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true]
  exact ⟨⟨h01.ne, h20.symm, h30.symm, h40.symm, h50.symm, h60.symm⟩,
         ⟨h12.ne, h31.symm, h41.symm, h51.symm, h61.symm⟩,
         ⟨h23.ne, h42.symm, h52.symm, h62.symm⟩,
         ⟨h34.ne, h53.symm, h63.symm⟩,
         ⟨h45.ne, h64.symm⟩, h56.ne⟩

/--
In a `NoC4` bipartite graph between disjoint sets `A` and `B`, any nonempty subset `T ⊆ A ∪ B`
with bipartite minimum degree ≥ 3 contains a simple alternating path of length 6 starting in `A`:
`a0 - b1 - a2 - b3 - a4 - b5 - a6` (`a_{2i} ∈ A`, `b_{2i+1} ∈ B`).
-/
theorem exists_bip_path6_of_noC4_minDeg_ge_three [DecidableEq V] [DecidableRel G.Adj]
    (h4 : NoC4 G) {A B T : Finset V} (hdisj : Disjoint A B)
    (hTsub : T ⊆ A ∪ B) (hne : T.Nonempty)
    (hmin : ∀ v ∈ T, 3 ≤ (T.filter (fun u => G.Adj v u ∧ ((v ∈ A ∧ u ∈ B) ∨ (v ∈ B ∧ u ∈ A)))).card) :
    ∃ a0 b1 a2 b3 a4 b5 a6 : V,
      a0 ∈ A ∧ b1 ∈ B ∧ a2 ∈ A ∧ b3 ∈ B ∧ a4 ∈ A ∧ b5 ∈ B ∧ a6 ∈ A ∧
      [a0, b1, a2, b3, a4, b5, a6].Nodup ∧
      G.Adj a0 b1 ∧ G.Adj b1 a2 ∧ G.Adj a2 b3 ∧ G.Adj b3 a4 ∧ G.Adj a4 b5 ∧ G.Adj b5 a6 := by
  let R (v u : V) : Prop := G.Adj v u ∧ ((v ∈ A ∧ u ∈ B) ∨ (v ∈ B ∧ u ∈ A))
  have hne_of_AB : ∀ {a b : V}, a ∈ A → b ∈ B → a ≠ b :=
    fun ha hb h => Finset.disjoint_left.mp hdisj ha (h ▸ hb)
  have hstepA : ∀ {a : V}, a ∈ T → a ∈ A →
      ∀ F : Finset V, F.card < 3 → ∃ b ∈ T, b ∈ B ∧ G.Adj a b ∧ b ∉ F := by
    intro a haT haA F hF
    obtain ⟨b, hbf, hbF⟩ := exists_mem_sdiff_of_card_lt (B := F) (A := T.filter (R a))
      (lt_of_lt_of_le hF (hmin a haT))
    obtain ⟨hbT, hab, hside⟩ := Finset.mem_filter.mp hbf
    have hbB : b ∈ B := by
      rcases hside with ⟨_, hbB⟩ | ⟨haB, _⟩
      · exact hbB
      · exact absurd haA (Finset.disjoint_right.mp hdisj haB)
    exact ⟨b, hbT, hbB, hab, hbF⟩
  have hstepB : ∀ {b : V}, b ∈ T → b ∈ B →
      ∀ F : Finset V, F.card < 3 → ∃ a ∈ T, a ∈ A ∧ G.Adj b a ∧ a ∉ F := by
    intro b hbT hbB F hF
    obtain ⟨a, haf, haF⟩ := exists_mem_sdiff_of_card_lt (B := F) (A := T.filter (R b))
      (lt_of_lt_of_le hF (hmin b hbT))
    obtain ⟨haT, hba, hside⟩ := Finset.mem_filter.mp haf
    have haA : a ∈ A := by
      rcases hside with ⟨hbA, _⟩ | ⟨_, haA⟩
      · exact absurd hbB (Finset.disjoint_left.mp hdisj hbA)
      · exact haA
    exact ⟨a, haT, haA, hba, haF⟩
  have ha0_ex : ∃ a0 ∈ T, a0 ∈ A := by
    obtain ⟨v, hvT⟩ := hne
    rcases Finset.mem_union.mp (hTsub hvT) with hvA | hvB
    · exact ⟨v, hvT, hvA⟩
    · obtain ⟨a0, ha0T, ha0A, _, _⟩ := hstepB hvT hvB ∅ (by simp)
      exact ⟨a0, ha0T, ha0A⟩
  obtain ⟨a0, ha0T, ha0A⟩ := ha0_ex
  obtain ⟨b1, hb1T, hb1B, h01, _⟩ := hstepA ha0T ha0A ∅ (by simp)
  obtain ⟨a2, ha2T, ha2A, h12, ha2n⟩ := hstepB hb1T hb1B {a0} (by simp)
  have ha20 : a2 ≠ a0 := by simpa using ha2n
  obtain ⟨b3, hb3T, hb3B, h23, hb3n⟩ := hstepA ha2T ha2A {b1} (by simp)
  have hb31 : b3 ≠ b1 := by simpa using hb3n
  obtain ⟨a4, ha4T, ha4A, h34, ha4n⟩ := hstepB hb3T hb3B {a0, a2}
    (lt_of_le_of_lt Finset.card_le_two (by omega))
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or, ← ne_eq] at ha4n
  obtain ⟨ha40, ha42⟩ := ha4n
  obtain ⟨b5, hb5T, hb5B, h45, hb5n⟩ := hstepA ha4T ha4A {b1, b3}
    (lt_of_le_of_lt Finset.card_le_two (by omega))
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or, ← ne_eq] at hb5n
  obtain ⟨hb51, hb53⟩ := hb5n
  obtain ⟨a6, _, ha6A, h56, ha6n⟩ := hstepB hb5T hb5B {a0, a4}
    (lt_of_le_of_lt Finset.card_le_two (by omega))
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or, ← ne_eq] at ha6n
  obtain ⟨ha60, ha64⟩ := ha6n
  have ha62 : a6 ≠ a2 := fun h => by
    subst h
    exact h4 ha42.symm hb53.symm h23 h34 h45 h56
  refine ⟨a0, b1, a2, b3, a4, b5, a6, ha0A, hb1B, ha2A, hb3B, ha4A, hb5B, ha6A, ?_,
    h01, h12, h23, h34, h45, h56⟩
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true]
  exact ⟨⟨hne_of_AB ha0A hb1B, ha20.symm, hne_of_AB ha0A hb3B, ha40.symm, hne_of_AB ha0A hb5B, ha60.symm⟩,
         ⟨(hne_of_AB ha2A hb1B).symm, hb31.symm, (hne_of_AB ha4A hb1B).symm, hb51.symm, (hne_of_AB ha6A hb1B).symm⟩,
         ⟨hne_of_AB ha2A hb3B, ha42.symm, hne_of_AB ha2A hb5B, ha62.symm⟩,
         ⟨(hne_of_AB ha4A hb3B).symm, hb53.symm, (hne_of_AB ha6A hb3B).symm⟩,
         ⟨hne_of_AB ha4A hb5B, ha64.symm⟩,
         (hne_of_AB ha6A hb5B).symm⟩

end Erdos64Diam4
