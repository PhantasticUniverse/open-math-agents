import OMAReductions.R_opg_acyclic_edge_coloring_R1

/-!
# Acyclic 6-edge-coloring reduction for `Δ = 4`: Basavaraju-Chandran (2009) + Wang-Shu-Wang (2012)

Splits `OMA.R_opg_acyclic_edge_coloring_R1.H1` (connected finite simple graphs with `G.maxDegree = 4`
admit an acyclic 6-edge-coloring) into three clean, self-contained classical theorems:
- `H1`: Basavaraju-Chandran (2009), Theorem 1 — every finite simple graph with `Δ ≤ 4` and no
  4-regular connected component admits an acyclic 6-edge-coloring.
- `H2`: Wang-Shu-Wang (2012), Theorem 1 — every connected 4-regular triangle-free finite simple
  graph admits an acyclic 6-edge-coloring.
- `H3`: Wang-Shu-Wang (2012), Theorem 2 — assuming non-4-regular `Δ ≤ 4` and triangle-free
  4-regular acyclic 6-edge-colorability, every connected 4-regular finite simple graph containing
  a triangle admits an acyclic 6-edge-coloring.
-/

namespace OMA.R_opg_acyclic_edge_coloring_R1_H1_R1

open SimpleGraph

/-- **Basavaraju-Chandran (2009), Theorem 1**: every finite simple graph with `Δ ≤ 4` and no
4-regular connected component admits an acyclic 6-edge-coloring. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ v : V, G.degree v ≤ 4) →
    (∀ v : V, ∃ w : V, G.Reachable v w ∧ G.degree w ≤ 3) →
    ∃ c : Sym2 V → Fin 6,
      (∀ u v w : V, G.Adj u v → G.Adj u w → v ≠ w → c s(u, v) ≠ c s(u, w)) ∧
      ∀ (x : V) (p : G.Walk x x), p.IsCycle → 3 ≤ (p.edges.map c).toFinset.card

/-- **Wang-Shu-Wang (2012), Theorem 1**: every connected 4-regular triangle-free finite simple
graph admits an acyclic 6-edge-coloring. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.Connected → (∀ v : V, G.degree v = 4) →
    (∀ a b d : V, G.Adj a b → G.Adj b d → ¬ G.Adj a d) →
    ∃ c : Sym2 V → Fin 6,
      (∀ u v w : V, G.Adj u v → G.Adj u w → v ≠ w → c s(u, v) ≠ c s(u, w)) ∧
      ∀ (x : V) (p : G.Walk x x), p.IsCycle → 3 ≤ (p.edges.map c).toFinset.card

/-- **Wang-Shu-Wang (2012), Theorem 2**: given acyclic 6-edge-colorability for non-4-regular
`Δ ≤ 4` graphs and triangle-free 4-regular graphs, every connected 4-regular finite simple graph
containing a triangle admits an acyclic 6-edge-coloring. -/
def H3 : Prop :=
  (∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ v : V, G.degree v ≤ 4) →
    (∀ v : V, ∃ w : V, G.Reachable v w ∧ G.degree w ≤ 3) →
    ∃ c : Sym2 V → Fin 6,
      (∀ u v w : V, G.Adj u v → G.Adj u w → v ≠ w → c s(u, v) ≠ c s(u, w)) ∧
      ∀ (x : V) (p : G.Walk x x), p.IsCycle → 3 ≤ (p.edges.map c).toFinset.card) →
  (∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.Connected → (∀ v : V, G.degree v = 4) →
    (∀ a b d : V, G.Adj a b → G.Adj b d → ¬ G.Adj a d) →
    ∃ c : Sym2 V → Fin 6,
      (∀ u v w : V, G.Adj u v → G.Adj u w → v ≠ w → c s(u, v) ≠ c s(u, w)) ∧
      ∀ (x : V) (p : G.Walk x x), p.IsCycle → 3 ≤ (p.edges.map c).toFinset.card) →
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.Connected → (∀ v : V, G.degree v = 4) →
    (∃ a b d : V, G.Adj a b ∧ G.Adj b d ∧ G.Adj a d) →
    ∃ c : Sym2 V → Fin 6,
      (∀ u v w : V, G.Adj u v → G.Adj u w → v ≠ w → c s(u, v) ≠ c s(u, w)) ∧
      ∀ (x : V) (p : G.Walk x x), p.IsCycle → 3 ≤ (p.edges.map c).toFinset.card

theorem main : H1 → H2 → H3 → OMA.R_opg_acyclic_edge_coloring_R1.H1 := by
  intro h1 h2 h3 V _ G _ hconn hmax4
  have hmax : ∀ v : V, G.degree v ≤ 4 := fun v =>
    le_trans (G.degree_le_maxDegree v) (le_of_eq hmax4)
  by_cases hreg : ∀ v : V, G.degree v = 4
  · by_cases htri : ∃ a b d : V, G.Adj a b ∧ G.Adj b d ∧ G.Adj a d
    · exact h3 h1 h2 V G hconn hreg htri
    · push Not at htri
      exact h2 V G hconn hreg htri
  · push Not at hreg
    obtain ⟨w, hw⟩ := hreg
    have hw3 : G.degree w ≤ 3 := by have := hmax w; omega
    exact h1 V G hmax (fun v => ⟨w, hconn v w, hw3⟩)

end OMA.R_opg_acyclic_edge_coloring_R1_H1_R1
