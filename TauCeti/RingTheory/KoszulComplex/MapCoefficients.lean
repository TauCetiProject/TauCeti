/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.ExteriorPower.MapCoefficients
public import TauCeti.RingTheory.KoszulComplex.Basis.Differential

/-!
# Additive maps on the coefficients of a Koszul complex

An additive map of coefficient groups need not be multiplicative, for example
extension of a smooth function by a cutoff. It gives a chain map if it intertwines
multiplication by each of the corresponding equations. The chosen bases have the
same index set, so the signs from deleting a basis vector agree.
-/

public section

noncomputable section

namespace TauCeti.koszulComplex

open TauCeti.exteriorPower

variable {R S M N ι : Type*} [CommRing R] [CommRing S] [AddCommGroup M]
  [AddCommGroup N] [Module R M] [Module S N] [LinearOrder ι]
  (b : Module.Basis ι R M) (c : Module.Basis ι S N) (f : R →+ S)

variable (φ : Module.Dual R M) (ψ : Module.Dual S N)
  (hf : ∀ i r, f (φ (b i) * r) = ψ (c i) * f r)

include hf in
private theorem koszulDifferential_mapCoefficients_smul_basis {n : ℕ}
    (s : Set.powersetCard ι (n + 1)) (r : R) :
    koszulDifferential ψ n (mapCoefficients b c f (n + 1) (r • b.exteriorPower (n + 1) s)) =
      mapCoefficients b c f n (koszulDifferential φ n (r • b.exteriorPower (n + 1) s)) := by
  rw [mapCoefficients_smul_basis, map_smul, map_smul,
    Module.Basis.koszulDifferential_basis_eq_sum b φ,
    Module.Basis.koszulDifferential_basis_eq_sum c ψ, Finset.smul_sum, Finset.smul_sum, map_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [b.koszulDifferential_coord_exteriorPower_basis_of_mem hi,
    c.koszulDifferential_coord_exteriorPower_basis_of_mem hi, ← mul_smul, ← mul_smul,
    smul_comm (_ * _) (ExteriorAlgebra.basisEraseSign i s.val),
    smul_comm (r * _) (ExteriorAlgebra.basisEraseSign i s.val), map_zsmul_unit,
    mapCoefficients_smul_basis, mul_comm r, hf, mul_comm (f r)]

include hf in
/-- The two differentials commute with every additive map intertwining multiplication
by each equation. -/
theorem koszulDifferential_mapCoefficients (n : ℕ) (x : ⋀[R]^(n + 1) M) :
    koszulDifferential ψ n (mapCoefficients b c f (n + 1) x) =
      mapCoefficients b c f n (koszulDifferential φ n x) := by
  rw [← (b.exteriorPower (n + 1)).linearCombination_repr x, Finsupp.linearCombination_apply,
    Finsupp.sum, map_sum, map_sum, map_sum, map_sum]
  exact Finset.sum_congr rfl fun s _ ↦
    koszulDifferential_mapCoefficients_smul_basis b c f φ ψ hf s _

end TauCeti.koszulComplex
