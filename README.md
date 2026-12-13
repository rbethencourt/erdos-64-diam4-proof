# Erdős Problem #64 — Diameter ≤ 4 & Radius ≤ 4 World Record (Lean 4.35.0-rc2)

Complete, zero-`sorry`, zero-`native_decide`, Lean 4.35.0-rc2 kernel-verified proof of Erdős Problem #64 (existence of a cycle of length $2^k$, $k \ge 2$) for all finite simple graphs of **radius at most 4** (covering **diameter up to 8**, and in particular **all graphs of diameter at most 4**) with $\delta(G) \ge 20$, plus a bonus **radius at most 3** (diameter up to 6) theorem with $\delta(G) \ge 12$ forcing $C_4 \lor C_8$.

## Main Kernel-Verified Theorems

Exported via `Erdos64Diam4` and `Solution`:

1. **`Erdos64Diam4.erdos_64.variants.minDegree_ge_twenty_rad_le_four_four_eight_or_sixteen`**
   ```lean
   ∀ (V : Type*) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
       G.minDegree ≥ 20 → (∃ v₀ : V, ∀ v : V, G.edist v₀ v ≤ 4) →
       ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ (c.length = 4 ∨ c.length = 8 ∨ c.length = 16)
   ```
2. **`Erdos64Diam4.erdos_64.variants.minDegree_ge_twenty_rad_le_four`**
   $$\delta(G) \ge 20 \land \operatorname{rad}(G) \le 4 \implies \exists k \ge 2,\; C_{2^k} \subseteq G.$$
3. **`Erdos64Diam4.erdos_64.variants.minDegree_ge_twenty_ediam_le_four_four_eight_or_sixteen`**
   $$\delta(G) \ge 20 \land \operatorname{ediam}(G) \le 4 \implies C_4 \lor C_8 \lor C_{16}.$$
4. **`Erdos64Diam4.erdos_64.variants.minDegree_ge_twenty_ediam_le_four`**
   $$\delta(G) \ge 20 \land \operatorname{ediam}(G) \le 4 \implies \exists k \ge 2,\; C_{2^k} \subseteq G.$$
5. **`Erdos64Diam4.erdos_64.variants.minDegree_ge_twelve_rad_le_three_four_or_eight`** *(Bonus — allows diameter up to 6!)*
   $$\delta(G) \ge 12 \land \operatorname{rad}(G) \le 3 \implies C_4 \lor C_8.$$
6. **`Erdos64Diam4.erdos_64.variants.minDegree_ge_twelve_rad_le_three`**
   $$\delta(G) \ge 12 \land \operatorname{rad}(G) \le 3 \implies \exists k \ge 2,\; C_{2^k} \subseteq G.$$

## Proof Architecture (BFS-Layer Degeneracy + Max-Cut + 16-Vertex Forbidden Tree)

Unlike diameter-$\le 3$ proofs that require multi-stage girth elimination ($C_3, C_5, C_6$), this proof requires **zero girth-elimination** and **zero spectral/Moore-graph theory**, working directly from a single BFS tree rooted at $v_0$ with layers $L_0 = \{v_0\}, L_1, L_2, L_3, L_4$:

- `Erdos64Diam4/Basic.lean` (706 lines): General `Fin n`-indexed cycle builder (`exists_cycle_of_fin`), degeneracy edge-sum bound (`sum_deg_le_of_degenerate`), Max-Cut bipartition lemma (`exists_max_cut_bipartition`), and greedy $P_7$ extractors for `NoC4` graphs (`δ ≥ 4`) and `NoC4` bipartite graphs (`δ ≥ 3`).
- `Erdos64Diam4/Layers.lean` (719 lines): BFS layering, unique `L₁`-parents on `L₂`, BFS tree parent chains `p₂, q₃, r₃, s₄, q₄, r₄`, and degeneracy bounds:
  - $\sum_{L_0 \leftrightarrow L_1} = 2|L_1|$, $\sum_{L_1} \le |L_1|$, $\sum_{L_1 \leftrightarrow L_2} = 2|L_2|$
  - $G[L_2]$ is 3-degenerate ($\le 6|L_2|$), $G[L_2, L_3]$ is 2-degenerate ($\le 4(|L_2|+|L_3|)$)
  - $G[L_3]$ is 3-degenerate ($\le 6|L_3|$), $G[L_3, L_4]$ is 2-degenerate ($\le 4(|L_3|+|L_4|)$)
  - Immediate corollary: $\operatorname{rad}(G) \le 3 \implies 12|V| \le \sum \deg \le 3|L_1| + 12|L_2| + 10|L_3| < 12|V|$, contradiction!
- `Erdos64Diam4/Layer4.lean` (945 lines):
  1. Max-Cut bipartition `(A, B)` of $L_4$ retaining $\ge \frac{1}{2}$ of internal edges.
  2. Greedy embedding of the 16-vertex tree `Path₁₂ + teeth(0, 6, 12)` into any `NoC4` bipartite subgraph with $\delta \ge 5$ (proving 4-degeneracy of the cut).
  3. Elementary 11-step contradiction showing `Path₁₂ + teeth(0, 6, 12)` cannot embed into $L_4$ without forming $C_4$, $C_8$, or $C_{16}$.
  4. Combining Max-Cut + 4-degeneracy yields $\sum_{L_4} \deg_{L_4} \le 16|L_4|$.
- `Erdos64Diam4.lean` (243 lines): Global degree-sum contradiction
  $$20|V| \le \sum_{v \in V} \deg(v) \le 0|L_0| + 3|L_1| + 12|L_2| + 14|L_3| + 20|L_4| < 20|V$$
  since $|L_0| = 1$.

## Verification

```bash
export PATH="$HOME/.elan/bin:$PATH"
lake build
```

All six theorems verify with exit code `0`, `0` errors, `0` warnings, `0` `sorry`, `0` `native_decide`, and standard axioms `[propext, Classical.choice, Quot.sound]` only.
