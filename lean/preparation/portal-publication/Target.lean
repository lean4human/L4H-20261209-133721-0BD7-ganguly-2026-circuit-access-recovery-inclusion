import Mathlib

open scoped BigOperators CStarAlgebra ComplexOrder MatrixOrder

/-- The odd neighbourhood of a vertex set in the binary adjacency matrix. -/
def GangulyCircuitAccess.oddNeighbourhood {n : ℕ}
    (M : Matrix (Fin n) (Fin n) (ZMod 2)) (Y : Finset (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun i => (∑ j ∈ Y, M i j) ≠ 0

open GangulyCircuitAccess

/-- The primitive Eulerian sets of Theorem 5 index the admissible circuits. -/
def GangulyCircuitAccess.primitiveEulerian {n : ℕ}
    (M : Matrix (Fin n) (Fin n) (ZMod 2)) (Y : Finset (Fin n)) : Prop :=
  Y.Nonempty ∧ Disjoint Y (oddNeighbourhood M Y) ∧
    ∀ Z : Finset (Fin n), Z.Nonempty → Z ⊆ Y → Z ≠ Y →
      ¬ oddNeighbourhood M Z ⊆ oddNeighbourhood M Y

/-- A player set contains the projected support of a circuit through the dealer. -/
def GangulyCircuitAccess.circuitAuthorized {n : ℕ}
    (M : Matrix (Fin n) (Fin n) (ZMod 2)) (d : Fin n) (A : Finset (Fin n)) : Prop :=
  d ∉ A ∧ ∃ Y : Finset (Fin n), primitiveEulerian M Y ∧
    d ∈ Y ∪ oddNeighbourhood M Y ∧ (Y ∪ oddNeighbourhood M Y).erase d ⊆ A

/-- The circuit family is upward closed on player sets by construction. -/
def GangulyCircuitAccess.quantumAccess {n : ℕ}
    (M : Matrix (Fin n) (Fin n) (ZMod 2)) (d : Fin n) : Prop :=
  (∃ A : Finset (Fin n), circuitAuthorized M d A) ∧
    ∀ A B : Finset (Fin n), circuitAuthorized M d A → circuitAuthorized M d B →
      (A ∩ B).Nonempty

/-- Computational-basis labels on a set of vertices. -/
abbrev GangulyCircuitAccess.Config {n : ℕ} (A : Finset (Fin n)) :=
  (i : A) → Fin 2

abbrev GangulyCircuitAccess.discarded {n : ℕ} (d : Fin n) (A : Finset (Fin n)) :=
  (Finset.univ.erase d) \ A

/-- Form the bits on the full graph from the dealer, retained and discarded bits. -/
def GangulyCircuitAccess.fullBits {n : ℕ} (d : Fin n) (A : Finset (Fin n))
    (s : Fin 2) (x : Config A) (z : Config (discarded d A)) (i : Fin n) : Fin 2 :=
  if i = d then s
  else if h : i ∈ A then x ⟨i, h⟩
  else if h : i ∈ discarded d A then z ⟨i, h⟩
  else 0

/-- The computational-basis entry of the dealer slice, normalized as in Proposition 8(3). -/
noncomputable def GangulyCircuitAccess.sliceEntry {n : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (d : Fin n) (A : Finset (Fin n))
    (s : Fin 2) (x : Config A) (z : Config (discarded d A)) : ℂ :=
  let b := fullBits d A s x z
  let phase : ℕ := ∑ i : Fin n, ∑ j : Fin n,
    if i < j ∧ G.Adj i j then (b i).val * (b j).val else 0
  (-1 : ℂ) ^ phase / (Real.sqrt ((2 : ℝ) ^ (n - 1)) : ℂ)

/-- The partial trace of the encoded matrix over the discarded players. -/
noncomputable def GangulyCircuitAccess.reducedEncoding {n : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (d : Fin n) (A : Finset (Fin n))
    (ρ : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Config A) (Config A) ℂ :=
  fun x y => ∑ z : Config (discarded d A), ∑ s : Fin 2, ∑ t : Fin 2,
    sliceEntry G d A s x z * ρ s t * star (sliceEntry G d A t y z)

/-- One completely positive trace-preserving map recovers every logical matrix. -/
def GangulyCircuitAccess.reconstructs {n : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (d : Fin n) (A : Finset (Fin n)) : Prop :=
  ∃ R : CompletelyPositiveMap (CStarMatrix (Config A) (Config A) ℂ)
      (CStarMatrix (Fin 2) (Fin 2) ℂ),
    (∀ σ : CStarMatrix (Config A) (Config A) ℂ, Matrix.trace (R σ) = Matrix.trace σ) ∧
    ∀ ρ : Matrix (Fin 2) (Fin 2) ℂ,
      R (CStarMatrix.ofMatrix (reducedEncoding G d A ρ)) = CStarMatrix.ofMatrix ρ

/-- Ganguly, Section VI, Problem 2. -/
def wishpool_target_prop : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (d : Fin n),
    GangulyCircuitAccess.quantumAccess (G.adjMatrix (ZMod 2)) d →
    ∀ A : Finset (Fin n), GangulyCircuitAccess.circuitAuthorized (G.adjMatrix (ZMod 2)) d A →
      GangulyCircuitAccess.reconstructs G d A
