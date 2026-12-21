-- trureturing-ref: 5f1bb01d92f79c036c93b564d2a7931573620ef4
import Target
import D5.S3.Quantum.Information.GangulyCircuitAccess.Recovery

open scoped BigOperators CStarAlgebra ComplexOrder MatrixOrder

open D5.S3.Quantum.Information.GangulyCircuitAccess
  (witnessGraph witnessMatrix witnessDealer witnessPlayers discarded fullConfig
    signedGraphEntry dealerSlices reducedEncoding logicalDensity logical_x_distinct
    witness_reduced_density_eq)

private def witnessSupports : Finset (Finset (Fin 7)) :=
  {{0, 2, 6}, {0, 3, 6}, {0, 5, 6}, {2, 3, 6}, {2, 5, 6}, {3, 5, 6},
    {0, 1, 2, 3}, {0, 1, 2, 5}, {0, 1, 3, 5}, {1, 2, 3, 5}}

private theorem frozen_generators_cover :
    ∀ Y : Finset (Fin 7), Disjoint Y (GangulyCircuitAccess.oddNeighbourhood witnessMatrix Y) →
      witnessDealer ∈ Y ∪ GangulyCircuitAccess.oddNeighbourhood witnessMatrix Y →
      ∃ S ∈ witnessSupports,
        S ⊆ (Y ∪ GangulyCircuitAccess.oddNeighbourhood witnessMatrix Y).erase witnessDealer := by
  decide +kernel

private theorem frozen_witness_authorized :
    GangulyCircuitAccess.circuitAuthorized witnessMatrix witnessDealer witnessPlayers := by
  refine ⟨by decide, {5}, ?_, by decide, by decide⟩
  refine ⟨by decide, by decide, ?_⟩
  intro Z hNonempty hSubset hProper
  obtain ⟨i, hi⟩ := hNonempty
  have h : i = (5 : Fin 7) := by simpa using hSubset hi
  subst i
  exact (hProper (Finset.Subset.antisymm hSubset (Finset.singleton_subset_iff.mpr hi))).elim

private theorem frozen_witness_quantum_access :
    GangulyCircuitAccess.quantumAccess witnessMatrix witnessDealer := by
  refine ⟨⟨witnessPlayers, frozen_witness_authorized⟩, ?_⟩
  have hInter : ∀ S ∈ witnessSupports, ∀ T ∈ witnessSupports, (S ∩ T).Nonempty := by
    decide +kernel
  intro A B hA hB
  obtain ⟨_, Y, hY, hDealerY, hSupportY⟩ := hA
  obtain ⟨_, Z, hZ, hDealerZ, hSupportZ⟩ := hB
  obtain ⟨S, hS, hSY⟩ := frozen_generators_cover Y hY.2.1 hDealerY
  obtain ⟨T, hT, hTZ⟩ := frozen_generators_cover Z hZ.2.1 hDealerZ
  obtain ⟨i, hi⟩ := hInter S hS T hT
  obtain ⟨hiS, hiT⟩ := Finset.mem_inter.mp hi
  exact ⟨i, Finset.mem_inter.mpr ⟨hSupportY (hSY hiS), hSupportZ (hTZ hiT)⟩⟩

private abbrev Retained := GangulyCircuitAccess.Config witnessPlayers
private abbrev UpstreamDiscarded := GangulyCircuitAccess.Config (discarded witnessDealer witnessPlayers)
private abbrev FrozenDiscarded :=
  GangulyCircuitAccess.Config (GangulyCircuitAccess.discarded witnessDealer witnessPlayers)

private theorem discarded_eq :
    GangulyCircuitAccess.discarded witnessDealer witnessPlayers =
      discarded witnessDealer witnessPlayers := by
  decide +kernel

private def discardedEquiv : UpstreamDiscarded ≃ FrozenDiscarded where
  toFun z i := z ⟨i.val, discarded_eq ▸ i.property⟩
  invFun z i := z ⟨i.val, discarded_eq.symm ▸ i.property⟩
  left_inv _ := by
    funext i
    rfl
  right_inv _ := by
    funext i
    rfl

private def frozenPhase (s : Fin 2) (x : Retained) (z : FrozenDiscarded) : ℕ :=
  let b := GangulyCircuitAccess.fullBits witnessDealer witnessPlayers s x z
  ∑ i : Fin 7, ∑ j : Fin 7,
    if i < j ∧ witnessGraph.Adj i j then (b i).val * (b j).val else 0

private theorem frozen_sign_eq :
    ∀ (s : Fin 2) (x : Retained) (z : UpstreamDiscarded),
      (-1 : ℤ) ^ frozenPhase s x (discardedEquiv z) =
        signedGraphEntry witnessMatrix (fullConfig witnessDealer witnessPlayers (z, x) s) := by
  intro s
  fin_cases s <;> decide +kernel

private theorem frozen_slice_eq (s : Fin 2) (x : Retained) (z : UpstreamDiscarded) :
    GangulyCircuitAccess.sliceEntry witnessGraph witnessDealer witnessPlayers s x (discardedEquiv z) =
      dealerSlices witnessGraph witnessDealer witnessPlayers (z, x) s := by
  change (-1 : ℂ) ^ frozenPhase s x (discardedEquiv z) /
      (Real.sqrt ((2 : ℝ) ^ (7 - 1 : ℕ)) : ℂ) =
    (signedGraphEntry witnessMatrix
      (fullConfig witnessDealer witnessPlayers (z, x) s) : ℂ) /
      (Real.sqrt ((2 : ℝ) ^ (7 - 1 : ℕ)) : ℂ)
  have hSign := congrArg (fun v : ℤ => (v : ℂ)) (frozen_sign_eq s x z)
  push_cast at hSign
  rw [hSign]

/-- Reindex the discarded trace and expand the two logical matrix products. -/
private theorem frozen_reduced_eq (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    GangulyCircuitAccess.reducedEncoding witnessGraph witnessDealer witnessPlayers ρ =
      reducedEncoding witnessGraph witnessDealer witnessPlayers ρ := by
  ext x y
  simp only [GangulyCircuitAccess.reducedEncoding, reducedEncoding, Matrix.trace,
    Matrix.diag_apply, Matrix.submatrix_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  symm
  refine Fintype.sum_equiv discardedEquiv _ _ ?_
  intro z
  simp only [frozen_slice_eq, Fin.sum_univ_two]; ring

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro hClaim
  obtain ⟨R, _, hR⟩ := hClaim 7 witnessGraph witnessDealer frozen_witness_quantum_access
    witnessPlayers frozen_witness_authorized
  have hCollision :
      GangulyCircuitAccess.reducedEncoding witnessGraph witnessDealer witnessPlayers (logicalDensity 1) =
        GangulyCircuitAccess.reducedEncoding witnessGraph witnessDealer witnessPlayers (logicalDensity (-1)) :=
    (frozen_reduced_eq _).trans (witness_reduced_density_eq.trans (frozen_reduced_eq _).symm)
  have hOutputs :=
    (hR (logicalDensity 1)).symm.trans
      ((congrArg (fun σ => R (CStarMatrix.ofMatrix σ)) hCollision).trans
        (hR (logicalDensity (-1))))
  exact logical_x_distinct (congrArg CStarMatrix.ofMatrix.symm hOutputs)
