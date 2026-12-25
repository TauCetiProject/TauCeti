/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.KoszulComplex.Basis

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

variable {R S M N ι : Type*} [CommRing R] [CommRing S] [AddCommGroup M]
  [AddCommGroup N] [Module R M] [Module S N] [LinearOrder ι]
  (b : Module.Basis ι R M) (c : Module.Basis ι S N) (f : R →+ S)

/-- Apply an additive map to every coefficient in the two exterior bases. -/
def mapCoefficients (n : ℕ) : ⋀[R]^n M →+ ⋀[S]^n N :=
  (c.exteriorPower n).repr.symm.toLinearMap.toAddMonoidHom.comp
    ((Finsupp.mapRange.addMonoidHom f).comp (b.exteriorPower n).repr.toLinearMap.toAddMonoidHom)

theorem repr_mapCoefficients (n : ℕ) (x : ⋀[R]^n M) :
    (c.exteriorPower n).repr (mapCoefficients b c f n x) =
      Finsupp.mapRange f f.map_zero ((b.exteriorPower n).repr x) :=
  (c.exteriorPower n).repr.apply_symm_apply _

theorem mapCoefficients_smul_basis {n : ℕ} (s : Set.powersetCard ι n) (r : R) :
    mapCoefficients b c f n (r • b.exteriorPower n s) = f r • c.exteriorPower n s := by
  apply (c.exteriorPower n).repr.injective
  rw [repr_mapCoefficients, map_smul, map_smul, Module.Basis.repr_self, Module.Basis.repr_self,
    Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul, mul_one, smul_eq_mul, mul_one,
    Finsupp.mapRange_single]

/-- In degree zero this is the original map on coefficients. -/
theorem zeroEquiv_mapCoefficients (x : ⋀[R]^0 M) :
    exteriorPower.zeroEquiv S N (mapCoefficients b c f 0 x) =
      f (exteriorPower.zeroEquiv R M x) := by
  rw [← (b.exteriorPower 0).linearCombination_repr x, Finsupp.linearCombination_apply,
    Finsupp.sum, map_sum, map_sum, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [mapCoefficients_smul_basis, map_smul, map_smul, exteriorPower.basis_apply,
    exteriorPower.basis_apply, exteriorPower.ιMulti_family, exteriorPower.ιMulti_family,
    exteriorPower.zeroEquiv_ιMulti, exteriorPower.zeroEquiv_ιMulti]
  simp

theorem mapCoefficients_smul {r : R} {s : S} (h : ∀ a, f (r * a) = s * f a)
    (n : ℕ) (x : ⋀[R]^n M) :
    mapCoefficients b c f n (r • x) = s • mapCoefficients b c f n x := by
  apply (c.exteriorPower n).repr.injective
  rw [repr_mapCoefficients, map_smul, map_smul, repr_mapCoefficients]
  ext i
  exact h _

theorem mapCoefficients_comp_smul (g : S →+ R) {r : R} (h : ∀ a, g (f a) = r * a)
    (n : ℕ) (x : ⋀[R]^n M) :
    mapCoefficients c b g n (mapCoefficients b c f n x) = r • x := by
  apply (b.exteriorPower n).repr.injective
  rw [repr_mapCoefficients, repr_mapCoefficients, map_smul]
  ext i
  exact h _

variable (φ : Module.Dual R M) (ψ : Module.Dual S N)
  (hf : ∀ i r, f (φ (b i) * r) = ψ (c i) * f r)

/-- Only the indices in the exterior product contribute to its differential,
even if the ambient basis has infinitely many indices. -/
theorem differential_basis_eq_sum {n : ℕ} (s : Set.powersetCard ι (n + 1)) :
    koszulDifferential φ n (b.exteriorPower (n + 1) s) =
      ∑ i ∈ s.val, φ (b i) • koszulDifferential (b.coord i) n (b.exteriorPower (n + 1) s) := by
  let g := ∑ i ∈ s.val, φ (b i) • b.coord i
  have h (i : ι) (hi : i ∈ s.val) : g (b i) = φ (b i) := by
    simp [g, LinearMap.sum_apply, Module.Basis.coord_apply, Finsupp.single_apply, hi]
  have hd : koszulDifferential φ n (b.exteriorPower (n + 1) s) =
      koszulDifferential g n (b.exteriorPower (n + 1) s) := by
    rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family, koszulDifferential_ιMulti,
      koszulDifferential_ιMulti]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s
      (Set.powersetCard.ofFinEmbEquiv.symm s j)).mp ⟨j, rfl⟩
    rw [Function.comp_apply, h _ hj]
  rw [hd, ← koszulDifferentialₗ_apply]
  unfold g
  rw [map_sum, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, LinearMap.smul_apply,
    koszulDifferentialₗ_apply]

include hf in
private theorem differential_mapCoefficients_basis {n : ℕ}
    (s : Set.powersetCard ι (n + 1)) (r : R) :
    koszulDifferential ψ n (mapCoefficients b c f (n + 1) (r • b.exteriorPower (n + 1) s)) =
      mapCoefficients b c f n (koszulDifferential φ n (r • b.exteriorPower (n + 1) s)) := by
  rw [mapCoefficients_smul_basis, map_smul, map_smul, differential_basis_eq_sum b φ,
    differential_basis_eq_sum c ψ, Finset.smul_sum, Finset.smul_sum, map_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [b.koszulDifferential_coord_exteriorPower_basis_of_mem hi,
    c.koszulDifferential_coord_exteriorPower_basis_of_mem hi, ← mul_smul, ← mul_smul,
    smul_comm (_ * _) (ExteriorAlgebra.basisEraseSign i s.val),
    smul_comm (r * _) (ExteriorAlgebra.basisEraseSign i s.val), map_zsmul_unit,
    mapCoefficients_smul_basis, mul_comm r, hf, mul_comm (f r)]

include hf in
/-- The two differentials commute with every additive map intertwining multiplication
by each equation. -/
theorem differential_mapCoefficients (n : ℕ) (x : ⋀[R]^(n + 1) M) :
    koszulDifferential ψ n (mapCoefficients b c f (n + 1) x) =
      mapCoefficients b c f n (koszulDifferential φ n x) := by
  rw [← (b.exteriorPower (n + 1)).linearCombination_repr x, Finsupp.linearCombination_apply,
    Finsupp.sum, map_sum, map_sum, map_sum, map_sum]
  exact Finset.sum_congr rfl fun s _ ↦ differential_mapCoefficients_basis b c f φ ψ hf s _

end TauCeti.koszulComplex
