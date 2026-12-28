/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Basic
import Mathlib.Topology.Instances.Matrix
import TauCeti.Algebra.Algebra.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Conjugation

/-!
# Torsion classes of vectors under adelic matrices

Let `R` be a Dedekind domain with fraction field `K`, `𝔸_f` its finite adeles and `Ô` the
integral finite adeles. For a finite type `n`, the diagonal map `K → 𝔸_f` induces an
isomorphism from `(K/R)ⁿ` to the `R`-module `T_n = (𝔸_f/Ô)ⁿ`
(`IsDedekindDomain.FiniteAdeleRing.quotientEquivQuotientIntegralAdeles`, coordinatewise).
A matrix `h ∈ M_{m×n}(𝔸_f)` gives the `R`-linear map `Kⁿ → T_m`, `y ↦ class of h y`, and for
`g ∈ GL_n(𝔸_f)` the *torsion class* `[y]_g` of `y ∈ Kⁿ` is the class of `g⁻¹ y`. Its kernel is
`Kⁿ ∩ g Ôⁿ`, and every class is a torsion class: `Kⁿ` is dense in `𝔸_fⁿ` and `g Ôⁿ` is an open
subgroup, so every coset `g a + g Ôⁿ` meets `Kⁿ`. The proof makes this explicit with a common
denominator `d` of `g⁻¹` and an approximation of `(g a)/d` by `Kⁿ` modulo `Ôⁿ`
(`IsDedekindDomain.FiniteAdeleRing.exists_sub_algebraMap_mem_integralAdeles`). So the torsion class
induces an isomorphism `Kⁿ ⧸ (Kⁿ ∩ g Ôⁿ) ≃ (𝔸_f/Ô)ⁿ`.

When the local integer rings are compact (for instance for the ring of integers of a number
field), every `R`-linear map `Kⁿ → T_m` is of the form `y ↦ class of h y`. For one coordinate,
let `ψ : K → 𝔸_f/Ô` be `R`-linear. For every nonzero `d ∈ R` the adeles `h` with
`[h/d] = ψ(1/d)` form a coset of `dÔ`, hence a nonempty compact set, and these sets decrease
along divisibility, so they have a common point `h`. Writing `y = b/d` gives
`ψ(y) = b·ψ(1/d) = [h y]`.

Finally `Kⁿ ∩ g Ôⁿ` is a finitely generated `R`-module spanning `Kⁿ`: if `d ∈ R` is a common
denominator of the entries of `g` and `g⁻¹`
(`IsDedekindDomain.FiniteAdeleRing.exists_mem_nonZeroDivisors_forall_mul_mem_integralAdeles`),
it contains `d Rⁿ` and is contained in `d⁻¹ Rⁿ`.

## Main definitions

* `IsDedekindDomain.FiniteAdeleRing.adelicTorsionEquiv`: `(K/R)ⁿ ≃ (𝔸_f/Ô)ⁿ`.
* `Matrix.mulVecQuotient`: the map `y ↦ class of h y` of a matrix `h` over `𝔸_f`.
* `Matrix.GeneralLinearGroup.torsionClass`: the map `y ↦ [y]_g`, the class of `g⁻¹ y`.
* `Matrix.GeneralLinearGroup.frameLattice`: the `R`-module `Kⁿ ∩ g Ôⁿ`.
* `Matrix.GeneralLinearGroup.torsionClassEquiv`: `Kⁿ ⧸ (Kⁿ ∩ g Ôⁿ) ≃ (𝔸_f/Ô)ⁿ`.

## Main results

* `LinearMap.exists_forall_eq_mk_mul`: if every local integer ring is compact, an `R`-linear map
  `ψ : K → 𝔸_f/Ô` is `y ↦ [h y]` for a single finite adele `h`.
* `LinearMap.exists_eq_mulVecQuotient`: if every local integer ring is compact, every `R`-linear
  map `Kⁿ → T_m` is `mulVecQuotient h` for a matrix `h` over `𝔸_f`.
* `IsDedekindDomain.FiniteAdeleRing.mk_comp_eq_zero_iff`,
  `Matrix.GeneralLinearGroup.torsionClass_eq_mk_comp`: the class of a vector of `𝔸_fⁿ` vanishes
  exactly when the vector is integral, and `[y]_g` is the class of `g⁻¹ y`.
* `IsDedekindDomain.FiniteAdeleRing.exists_addSubgroup_mk_comp_mem_iff`: a subgroup of `𝔸_fⁿ`
  containing `Ôⁿ` is the preimage of a subgroup of `(𝔸_f/Ô)ⁿ`.
* `IsDedekindDomain.FiniteAdeleRing.nsmul_mk_comp_eq_zero_iff`,
  `IsDedekindDomain.FiniteAdeleRing.smul_mk_comp_eq_zero_iff`: the class of a vector `z` of
  `𝔸_fⁿ` is killed by `r ∈ ℕ` or by `a ∈ R` exactly when `r z`, respectively `a z`, is integral.
* `IsDedekindDomain.FiniteAdeleRing.smul_mk_comp_eq_zero_iff_intValuation_mul_le`: the class of `z`
  is killed by `a` exactly when `|a|_u |z_i|_u ≤ 1` at all finite places `u`.
* `Matrix.GeneralLinearGroup.torsionClass_eq_adelicClass_iff`: for the class map
  `IsDedekindDomain.FiniteAdeleRing.adelicClass`, `[y']_g = [y]` exactly when `g⁻¹ y' - y` is
  integral.
* `Matrix.GeneralLinearGroup.torsionClass_surjective`: every class in `T_n` is a torsion class.
* `Matrix.GeneralLinearGroup.mem_of_forall_torsionClass_mem`: a closed condition on `𝔸_fⁿ` that
  holds at `g⁻¹ y` for every `y ∈ Kⁿ` with `[y]_g` in a set `S` of classes holds at every vector
  whose class lies in `S`, as the vectors `g⁻¹ y` are dense.
* `Matrix.GeneralLinearGroup.map_mk_comp_eq_map_mk_comp_mulVec`: if `T [y]_g = T' [y]_h` for every
  `y ∈ Kⁿ`, with `T'` injective, then `T` of the class of any `u ∈ 𝔸_fⁿ` is `T'` of the class of
  `h⁻¹ g u`.
* `Matrix.GeneralLinearGroup.fg_frameLattice`,
  `Matrix.GeneralLinearGroup.span_frameLattice_eq_top`: `Kⁿ ∩ g Ôⁿ` is finitely generated and
  spans `Kⁿ`.
* `Matrix.GeneralLinearGroup.mulVec_mem_frameLattice`: `z ∈ M_n(K)` carries `Kⁿ ∩ g Ôⁿ` into
  `Kⁿ ∩ g' Ôⁿ` when `g'⁻¹ z g` is integral; in particular
  `Matrix.GeneralLinearGroup.frameLattice_le_frameLattice_mul`: `Kⁿ ∩ g Ôⁿ ⊆ Kⁿ ∩ g h Ôⁿ` when
  `h⁻¹` is integral.
* `Matrix.GeneralLinearGroup.torsionClass_map_mul_mulVec`,
  `Matrix.GeneralLinearGroup.mulVec_mem_frameLattice_map_mul_iff`: change of rational basis,
  `[z y]_{z g} = [y]_g` for `z ∈ GL_n(K)`.

## References

* the folder `grh` of https://github.com/lsernau/grh-lean at commit
  72fead102f663d5c7a407964a13dc0cf9d977207 (`New.AdelicTorsion`,
  `New.Variety.exists_matrix_torsionClass_eq`, `New.torsionClass_mulVec_eq_zero`,
  `New.Variety.realVecAction_mem_frameLattice`; the density argument of
  `Matrix.GeneralLinearGroup.mem_of_forall_torsionClass_mem` follows the proof of
  `New.ThetaTori.PeriodMap.dualLattice_inf_latticeOver_top` in
  `Lib/Shimura/ThetaModuli/PELThetaTori.lean`;
  `IsDedekindDomain.FiniteAdeleRing.exists_addSubgroup_mk_comp_mem_iff` is the step `mem_map` of
  `New.Variety.exists_forall_dvd_exists_isSafeGoodPEL` in
  `Lib/Shimura/IntegralModel/PELDataExistence.lean`).
* `Matrix.GeneralLinearGroup.map_mk_comp_eq_map_mk_comp_mulVec` is adapted from
  `New.Variety.torsionClass_mulVec_eq_of_mem_levelGU` in
  `src/Lib/Shimura/IntegralModel/UniversalFamily.lean` of
  https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
  descended from https://github.com/lsernau/grh-lean).
* `IsDedekindDomain.FiniteAdeleRing.smul_mk_comp_eq_zero_iff_intValuation_mul_le` is adapted from
  `New.Variety.smul_torsionClass_eq_zero_iff` in
  `src/Lib/Shimura/CongruenceRelation/HeckeNeighbours.lean` of
  https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
  descended from https://github.com/lsernau/grh-lean).
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Matrix
open scoped nonZeroDivisors

variable {R : Type*} [CommRing R] [IsDedekindDomain R] {K : Type*} [Field K] [Algebra R K]
  [IsFractionRing R K]

namespace IsDedekindDomain.FiniteAdeleRing

variable (R K) in
/-- The diagonal map `K → 𝔸_f` induces, coordinatewise, an `R`-linear isomorphism from
`(K/R)ⁿ` to `(𝔸_f/Ô)ⁿ`. -/
def adelicTorsionEquiv (n : Type*) : (n → K ⧸ (1 : Submodule R K)) ≃ₗ[R] n → AdeleQuotient R K :=
  LinearEquiv.piCongrRight fun _ ↦ quotientEquivQuotientIntegralAdeles R K

@[simp]
theorem adelicTorsionEquiv_apply {n : Type*} (y : n → K ⧸ (1 : Submodule R K)) (i : n) :
    adelicTorsionEquiv R K n y i = quotientEquivQuotientIntegralAdeles R K (y i) :=
  (rfl)

/-- The class of a vector of `𝔸_fⁿ` in `(𝔸_f/Ô)ⁿ` vanishes exactly when the vector is
integral. -/
theorem mk_comp_eq_zero_iff {n : Type*} {z : n → FiniteAdeleRing R K} :
    Submodule.Quotient.mk (p := Subalgebra.toSubmodule (integralAdeles R K)) ∘ z = 0 ↔
      ∀ i, z i ∈ integralAdeles R K := by
  simp [funext_iff, Submodule.Quotient.mk_eq_zero]

/-- **Subgroups of `(𝔸_f/Ô)ⁿ` from subgroups of `𝔸_fⁿ`.** A subgroup `H` of `𝔸_fⁿ` that contains
the integral vectors is the preimage of a subgroup of `(𝔸_f/Ô)ⁿ`, its image: the class of `y`
lies in that subgroup exactly when `y ∈ H`. -/
theorem exists_addSubgroup_mk_comp_mem_iff {n : Type*} (H : AddSubgroup (n → FiniteAdeleRing R K))
    (hH : ∀ z : n → FiniteAdeleRing R K, (∀ i, z i ∈ integralAdeles R K) → z ∈ H) :
    ∃ H' : AddSubgroup (n → AdeleQuotient R K), ∀ y : n → FiniteAdeleRing R K,
      Submodule.Quotient.mk ∘ y ∈ H' ↔ y ∈ H := by
  set f := (Subalgebra.toSubmodule (integralAdeles R K)).mkQ.toAddMonoidHom.compLeft n
  have hf (y : n → FiniteAdeleRing R K) : f y = Submodule.Quotient.mk ∘ y := by
    ext
    simp [f]
  have hker : f.ker ≤ H := fun z hz ↦ hH z (mk_comp_eq_zero_iff.mp (by rwa [← hf]))
  refine ⟨H.map f, fun y ↦ ?_⟩
  rw [← hf, ← AddSubgroup.mem_comap, AddSubgroup.comap_map_eq_self hker]

/-- The class of a vector `z` of `𝔸_fⁿ` in `(𝔸_f/Ô)ⁿ` is killed by `r` exactly when `r z` is
integral. -/
theorem nsmul_mk_comp_eq_zero_iff {n : Type*} {r : ℕ} {z : n → FiniteAdeleRing R K} :
    r • (Submodule.Quotient.mk (p := Subalgebra.toSubmodule (integralAdeles R K)) ∘ z) = 0 ↔
      ∀ i, (r : FiniteAdeleRing R K) * z i ∈ integralAdeles R K := by
  have : r • (Submodule.Quotient.mk (p := Subalgebra.toSubmodule (integralAdeles R K)) ∘ z) =
      Submodule.Quotient.mk ∘ fun i ↦ (r : FiniteAdeleRing R K) * z i := by
    ext i
    simp only [Pi.smul_apply, Function.comp_apply, ← nsmul_eq_mul]
    exact (map_nsmul (Submodule.mkQ _) r (z i)).symm
  rw [this, mk_comp_eq_zero_iff]

/-- The class of a vector `z` of `𝔸_fⁿ` in `(𝔸_f/Ô)ⁿ` is killed by `a ∈ R` exactly when `a z` is
integral. -/
theorem smul_mk_comp_eq_zero_iff {n : Type*} {a : R} {z : n → FiniteAdeleRing R K} :
    a • (Submodule.Quotient.mk (p := Subalgebra.toSubmodule (integralAdeles R K)) ∘ z) = 0 ↔
      ∀ i, algebraMap R (FiniteAdeleRing R K) a * z i ∈ integralAdeles R K := by
  have : a • (Submodule.Quotient.mk (p := Subalgebra.toSubmodule (integralAdeles R K)) ∘ z) =
      Submodule.Quotient.mk ∘ fun i ↦ algebraMap R (FiniteAdeleRing R K) a * z i := by
    ext i
    rw [Pi.smul_apply, Function.comp_apply, Function.comp_apply, ← Algebra.smul_def]
    exact (Submodule.Quotient.mk_smul _ a (z i)).symm
  rw [this, mk_comp_eq_zero_iff]

/-- The class of `z ∈ 𝔸_fⁿ` in `(𝔸_f/Ô)ⁿ` is killed by `a ∈ R` exactly when `|a|_u |z_i|_u ≤ 1` for
all coordinates `i` and all finite places `u`: the placewise form of `smul_mk_comp_eq_zero_iff`. -/
theorem smul_mk_comp_eq_zero_iff_intValuation_mul_le {n : Type*} {a : R}
    {z : n → FiniteAdeleRing R K} :
    a • (Submodule.Quotient.mk (p := Subalgebra.toSubmodule (integralAdeles R K)) ∘ z) = 0 ↔
      ∀ (i : n) (u : HeightOneSpectrum R), u.intValuation a * Valued.v (z i u) ≤ 1 := by
  refine smul_mk_comp_eq_zero_iff.trans (forall_congr' fun i ↦ mem_integralAdeles.trans
    (forall_congr' fun u ↦ ?_))
  rw [FiniteAdeleRing.mul_apply, HeightOneSpectrum.mem_adicCompletionIntegers, map_mul,
    IsScalarTower.algebraMap_apply R K (FiniteAdeleRing R K), FiniteAdeleRing.algebraMap_apply,
    HeightOneSpectrum.valuedAdicCompletion_eq_valuation', HeightOneSpectrum.valuation_of_algebraMap]

/-- If `a ∈ R` kills the class of `z ∈ 𝔸_fⁿ` in `(𝔸_f/Ô)ⁿ`, then `z` is integral at every finite
place `u` that does not contain `a`. -/
theorem valued_apply_le_one_of_smul_mk_comp_eq_zero {n : Type*} {a : R}
    {z : n → FiniteAdeleRing R K}
    (h : a • (Submodule.Quotient.mk (p := Subalgebra.toSubmodule (integralAdeles R K)) ∘ z) = 0)
    {u : HeightOneSpectrum R} (ha : a ∉ u.asIdeal) (i : n) : Valued.v (z i u) ≤ 1 := by
  simpa only [HeightOneSpectrum.intValuation_eq_one_iff.2 ha, one_mul] using
    smul_mk_comp_eq_zero_iff_intValuation_mul_le.1 h i u

/-- The class `[y] ∈ (𝔸_f/Ô)ⁿ` of a vector `y` of finite adeles. -/
abbrev adelicClass {n : Type*} (y : n → FiniteAdeleRing R K) : n → AdeleQuotient R K :=
  Submodule.Quotient.mk ∘ y

/-- The `R`-linear map `K → 𝔸_f/Ô`, `y ↦ [h y]`, of a finite adele `h`. -/
private def mulMkQ (h : FiniteAdeleRing R K) : K →ₗ[R] AdeleQuotient R K :=
  (Subalgebra.toSubmodule (integralAdeles R K)).mkQ ∘ₗ LinearMap.mulLeft R h ∘ₗ
    (Algebra.linearMap K (FiniteAdeleRing R K)).restrictScalars R

private theorem mulMkQ_apply (h : FiniteAdeleRing R K) (y : K) :
    mulMkQ h y = Submodule.Quotient.mk (h * algebraMap K (FiniteAdeleRing R K) y) :=
  (rfl)

/-- If `d` clears the denominators of `M`, then `d • M w` is integral for an integral vector `w`. -/
private theorem smul_mulVec_mem_integralAdeles {m n : Type*} [Fintype n]
    {M : Matrix m n (FiniteAdeleRing R K)} {d : R}
    (hd : ∀ i j, M i j * algebraMap R (FiniteAdeleRing R K) d ∈ integralAdeles R K)
    {w : n → FiniteAdeleRing R K} (hw : ∀ j, w j ∈ integralAdeles R K) (i : m) :
    (d • (M *ᵥ w)) i ∈ integralAdeles R K := by
  rw [← smul_mulVec]
  exact sum_mem fun j _ ↦ mul_mem (by simpa [Algebra.smul_def, mul_comm] using hd i j) (hw j)

/-- The diagonal image of a single-coordinate vector is a single-coordinate vector. -/
private theorem algebraMap_comp_single {n : Type*} [DecidableEq n] (j : n) (t : K) :
    (fun k ↦ algebraMap K (FiniteAdeleRing R K) ((Pi.single j t : n → K) k)) =
      Pi.single j (algebraMap K (FiniteAdeleRing R K) t) :=
  funext <| Pi.apply_single (fun _ ↦ algebraMap K (FiniteAdeleRing R K)) (fun _ ↦ map_zero _) j t

end IsDedekindDomain.FiniteAdeleRing

variable {m n : Type*} [Fintype n]

namespace Matrix

/-- The `R`-linear map `Kⁿ → (𝔸_f/Ô)ᵐ`, `y ↦ class of h y`, of a matrix `h` over the finite
adeles. -/
def mulVecQuotient (h : Matrix m n (FiniteAdeleRing R K)) : (n → K) →ₗ[R] m → AdeleQuotient R K :=
  (Subalgebra.toSubmodule (integralAdeles R K)).mkQ.compLeft m ∘ₗ
    (h.mulVecLin.restrictScalars R) ∘ₗ
      ((Algebra.linearMap K (FiniteAdeleRing R K)).restrictScalars R).compLeft n

@[simp]
theorem mulVecQuotient_apply (h : Matrix m n (FiniteAdeleRing R K)) (y : n → K) (i : m) :
    h.mulVecQuotient y i =
      Submodule.Quotient.mk ((h *ᵥ fun j ↦ algebraMap K (FiniteAdeleRing R K) (y j)) i) :=
  (rfl)

end Matrix

namespace LinearMap

/-- **An `R`-linear map `K → 𝔸_f/Ô` is multiplication by a finite adele**: if every local integer
ring is compact, there is a single finite adele `h` with `ψ(y) = [h y]` for every `y ∈ K`. -/
theorem exists_forall_eq_mk_mul
    [∀ v : HeightOneSpectrum R, CompactSpace (v.adicCompletionIntegers K)]
    (ψ : K →ₗ[R] AdeleQuotient R K) :
    ∃ h : FiniteAdeleRing R K, ∀ y : K,
      ψ y = Submodule.Quotient.mk (h * algebraMap K (FiniteAdeleRing R K) y) := by
  let ι := algebraMap K (FiniteAdeleRing R K)
  let C : R⁰ → Set (FiniteAdeleRing R K) := fun d ↦
    {h | mulMkQ h (algebraMap R K d)⁻¹ = ψ (algebraMap R K d)⁻¹}
  have hne (d : R⁰) : algebraMap R K d ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors d.property
  have hsub (d d' : R⁰) : C (d * d') ⊆ C d := fun h hh ↦ by
    simp only [C, Set.mem_ofPred_eq, Submonoid.coe_mul] at hh ⊢
    rw [TauCeti.inv_algebraMap_eq_smul_inv_algebraMap_mul (hne d'), map_smul, map_smul, hh]
  choose a ha using fun d : R⁰ ↦ Submodule.Quotient.mk_surjective _ (ψ (algebraMap R K d)⁻¹)
  have hC (d : R⁰) : C d = (fun h ↦ h * ι (algebraMap R K d)⁻¹ - a d) ⁻¹'
      (integralAdeles R K : Set (FiniteAdeleRing R K)) := by
    ext h
    simp only [C, ι, Set.mem_ofPred_eq, Set.mem_preimage, mulMkQ_apply, ← ha,
      Submodule.Quotient.eq,
      Subalgebra.mem_toSubmodule, SetLike.mem_coe]
  have hcl (d : R⁰) : IsClosed (C d) := by
    rw [hC]
    exact (isClosed_integralAdeles R K).preimage (by fun_prop)
  have h1 : IsCompact (C 1) := by
    have : C 1 = (· + a 1) '' (integralAdeles R K : Set (FiniteAdeleRing R K)) := by
      rw [hC, OneMemClass.coe_one, map_one, inv_one, map_one]
      ext h
      simp only [Set.mem_preimage, mul_one, Set.mem_image]
      exact ⟨fun hh ↦ ⟨_, hh, sub_add_cancel h _⟩, by rintro ⟨z, hz, rfl⟩; simpa using hz⟩
    rw [this]
    exact isCompact_integralAdeles.image (by fun_prop)
  obtain ⟨h, hh⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed C
    (fun d d' ↦ ⟨d * d', hsub d d', mul_comm d d' ▸ hsub d' d⟩)
    (fun d ↦ ⟨a d * ι (algebraMap R K d), by
      simp [C, mulMkQ_apply, mul_assoc, ← map_mul, ι, ha, hne d]⟩)
    (fun d ↦ h1.of_isClosed_subset (hcl d) (one_mul d ▸ hsub 1 d)) hcl
  refine ⟨h, fun y ↦ ?_⟩
  obtain ⟨b, d, hd0, rfl⟩ := IsFractionRing.div_surjective (A := R) y
  have hd : mulMkQ h (algebraMap R K d)⁻¹ = ψ (algebraMap R K d)⁻¹ :=
    Set.mem_iInter.mp hh ⟨d, hd0⟩
  have hy : algebraMap R K b / algebraMap R K d = b • (algebraMap R K d)⁻¹ := by
    rw [Algebra.smul_def, div_eq_mul_inv]
  rw [← mulMkQ_apply, hy, map_smul, map_smul, hd]

/-- **Every `R`-linear map `Kⁿ → (𝔸_f/Ô)ᵐ` is `y ↦ class of h y`** for a matrix `h` over the
finite adeles, if every local integer ring is compact. -/
theorem exists_eq_mulVecQuotient
    [∀ v : HeightOneSpectrum R, CompactSpace (v.adicCompletionIntegers K)]
    (φ : (n → K) →ₗ[R] m → AdeleQuotient R K) :
    ∃ h : Matrix m n (FiniteAdeleRing R K), φ = h.mulVecQuotient := by
  classical
  choose h hh using fun i j ↦
    exists_forall_eq_mk_mul ((LinearMap.proj i).comp (φ.comp (LinearMap.single R (fun _ ↦ K) j)))
  refine ⟨Matrix.of h, LinearMap.pi_ext fun j t ↦ funext fun i ↦ ?_⟩
  simp only [mulVecQuotient_apply, algebraMap_comp_single, mulVec_single, Pi.smul_apply, col_apply,
    op_smul_eq_mul, of_apply, ← hh i j t, LinearMap.comp_apply, LinearMap.proj_apply,
    LinearMap.coe_single]

end LinearMap

variable [DecidableEq n]

namespace Matrix.GeneralLinearGroup

/-- The **torsion class** `[y]_g ∈ (𝔸_f/Ô)ⁿ` of `y ∈ Kⁿ` under `g ∈ GL_n(𝔸_f)`: the class of
`g⁻¹ y`. -/
def torsionClass (g : GL n (FiniteAdeleRing R K)) : (n → K) →ₗ[R] n → AdeleQuotient R K :=
  (↑g⁻¹ : Matrix n n (FiniteAdeleRing R K)).mulVecQuotient

@[simp]
theorem torsionClass_apply (g : GL n (FiniteAdeleRing R K)) (y : n → K) (i : n) :
    g.torsionClass y i = Submodule.Quotient.mk
      (((↑g⁻¹ : Matrix n n (FiniteAdeleRing R K)) *ᵥ fun j ↦ algebraMap K _ (y j)) i) :=
  (rfl)

/-- The torsion class `[y]_g` is the class of `g⁻¹ y`, as a function of the coordinates. -/
theorem torsionClass_eq_mk_comp (g : GL n (FiniteAdeleRing R K)) (y : n → K) :
    g.torsionClass y = Submodule.Quotient.mk ∘
      ((↑g⁻¹ : Matrix n n (FiniteAdeleRing R K)) *ᵥ fun j ↦ algebraMap K _ (y j)) :=
  funext (torsionClass_apply g y)

/-- The torsion class `[y']_g` is the class of `y` exactly when `g⁻¹ y' - y` is integral. -/
theorem torsionClass_eq_adelicClass_iff (g : GL n (FiniteAdeleRing R K)) (y' : n → K)
    (y : n → FiniteAdeleRing R K) : g.torsionClass y' = adelicClass y ↔ ∀ i,
      (((↑g⁻¹ : Matrix n n (FiniteAdeleRing R K)) *ᵥ fun j ↦ algebraMap K _ (y' j)) - y) i ∈
        integralAdeles R K := by
  simp only [funext_iff, torsionClass_apply, Function.comp_apply, Submodule.Quotient.eq,
    Subalgebra.mem_toSubmodule, Pi.sub_apply]

/-- **Every class of `(𝔸_f/Ô)ⁿ` is a torsion class.** -/
theorem torsionClass_surjective (g : GL n (FiniteAdeleRing R K)) :
    Function.Surjective g.torsionClass := by
  intro t
  choose a ha using fun i ↦ Submodule.Quotient.mk_surjective _ (t i)
  obtain ⟨d, hd0, hd⟩ := exists_mem_nonZeroDivisors_forall_mul_mem_integralAdeles
    fun p : n × n ↦ (↑g⁻¹ : Matrix n n (FiniteAdeleRing R K)) p.1 p.2
  set ι := algebraMap K (FiniteAdeleRing R K)
  have hδ : algebraMap R (FiniteAdeleRing R K) d * ι (algebraMap R K d)⁻¹ = 1 := by
    rw [IsScalarTower.algebraMap_apply R K, ← map_mul,
      mul_inv_cancel₀ (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hd0), map_one]
  choose x hx using fun j ↦ exists_sub_algebraMap_mem_integralAdeles
    (((g : Matrix n n (FiniteAdeleRing R K)) *ᵥ a) j * ι (algebraMap R K d)⁻¹)
  refine ⟨fun j ↦ algebraMap R K d * x j, funext fun i ↦ ?_⟩
  -- `d x = g a - d w` with `w` integral, so `g⁻¹ (d x) - a = -(d • g⁻¹ w)` is integral
  have hv : (fun j ↦ ι (algebraMap R K d * x j)) =
      (g : Matrix n n (FiniteAdeleRing R K)) *ᵥ a - d • fun j ↦
        ((g : Matrix n n (FiniteAdeleRing R K)) *ᵥ a) j * ι (algebraMap R K d)⁻¹ - ι (x j) := by
    funext j
    rw [Pi.sub_apply, Pi.smul_apply]
    simp only [Algebra.smul_def, map_mul,
      ← IsScalarTower.algebraMap_apply, ι]
    linear_combination (((g : Matrix n n _) *ᵥ a) j) * hδ
  rw [torsionClass_apply, hv, ← ha i, Submodule.Quotient.eq, Subalgebra.mem_toSubmodule,
    mulVec_sub, inv_mulVec_mulVec, mulVec_smul, Pi.sub_apply, sub_sub_cancel_left]
  exact neg_mem (smul_mulVec_mem_integralAdeles (fun i j ↦ hd (i, j)) (fun j ↦ hx j) i)

/-- **Closed conditions extend from rational representatives.** Let `S` be a set of classes in
`(𝔸_f/Ô)ⁿ` and `P` a closed subset of `𝔸_fⁿ`. If `g⁻¹ y ∈ P` for every `y ∈ Kⁿ` with `[y]_g ∈ S`,
then every `z ∈ 𝔸_fⁿ` whose class lies in `S` lies in `P`: these `z` form an open set, in which
the vectors `g⁻¹ y`, `y ∈ Kⁿ`, are dense. -/
theorem mem_of_forall_torsionClass_mem (g : GL n (FiniteAdeleRing R K))
    {S : Set (n → AdeleQuotient R K)} {P : Set (n → FiniteAdeleRing R K)} (hP : IsClosed P)
    (h : ∀ y : n → K, g.torsionClass y ∈ S →
      ((↑g⁻¹ : Matrix n n (FiniteAdeleRing R K)) *ᵥ fun j ↦ algebraMap K _ (y j)) ∈ P)
    {z : n → FiniteAdeleRing R K} (hz : Submodule.Quotient.mk ∘ z ∈ S) : z ∈ P := by
  set U : Set (n → FiniteAdeleRing R K) := {z | Submodule.Quotient.mk ∘ z ∈ S}
  -- `U` is a union of cosets of the open subgroup `Ôⁿ`
  have hU : IsOpen U := by
    refine isOpen_iff_forall_mem_open.mpr fun z hz ↦ ⟨{z' | ∀ i, z' i - z i ∈ integralAdeles R K},
      fun z' hz' ↦ ?_, ?_, fun i ↦ by simp⟩
    · have : Submodule.Quotient.mk (p := Subalgebra.toSubmodule (integralAdeles R K)) ∘ z' =
          Submodule.Quotient.mk ∘ z :=
        funext fun i ↦ (Submodule.Quotient.eq _).mpr (hz' i)
      simpa [U, this] using hz
    · rw [Set.ofPred_forall]
      exact isOpen_iInter_of_finite fun i ↦ (isOpen_integralAdeles R K).preimage (by fun_prop)
  -- the vectors `g⁻¹ y` are dense, as the image of the dense set `Kⁿ` under a homeomorphism
  have hK : DenseRange fun (y : n → K) (j : n) ↦ algebraMap K (FiniteAdeleRing R K) (y j) :=
    DenseRange.piMap fun _ ↦ denseRange_algebraMap R K
  have hg : Function.Surjective fun v : n → FiniteAdeleRing R K ↦
      (↑g⁻¹ : Matrix n n (FiniteAdeleRing R K)) *ᵥ v :=
    fun v ↦ ⟨(↑g : Matrix n n (FiniteAdeleRing R K)) *ᵥ v, inv_mulVec_mulVec g v⟩
  have hD := hg.denseRange.comp hK (continuous_const.matrix_mulVec continuous_id)
  refine closure_minimal ?_ hP (hD.open_subset_closure_inter hU hz)
  rintro _ ⟨hy, ⟨y, rfl⟩⟩
  exact h y (by rwa [torsionClass_eq_mk_comp])

/-- **Torsion classes of different frames.** Let `g, h ∈ GL_n(𝔸_f)` and let `T`, `T'` be maps from
`(𝔸_f / Ô)ⁿ` with `T'` injective and `T [y]_g = T' [y]_h` for every `y ∈ Kⁿ`. Then `T` of the
class of any `u ∈ 𝔸_fⁿ` is `T'` of the class of `h⁻¹ g u`. -/
theorem map_mk_comp_eq_map_mk_comp_mulVec {G : Type*} {T T' : (n → AdeleQuotient R K) → G}
    {g h : GL n (FiniteAdeleRing R K)} (hT' : Function.Injective T')
    (hgh : ∀ y : n → K, T (g.torsionClass y) = T' (h.torsionClass y))
    (u : n → FiniteAdeleRing R K) :
    T (Submodule.Quotient.mk ∘ u) =
      T' (Submodule.Quotient.mk ∘ ((↑(h⁻¹ * g) : Matrix n n (FiniteAdeleRing R K)) *ᵥ u)) := by
  obtain ⟨y₀, hy₀⟩ := g.torsionClass_surjective (Submodule.Quotient.mk ∘ u)
  -- the vectors in the class of `u` are sent by `h⁻¹ g` into the class `[y₀]_h`
  set v : n → FiniteAdeleRing R K :=
    (↑h⁻¹ : Matrix n n (FiniteAdeleRing R K)) *ᵥ fun j ↦ algebraMap K _ (y₀ j)
  have hP : IsClosed {u' : n → FiniteAdeleRing R K | ∀ i,
      ((↑(h⁻¹ * g) : Matrix n n (FiniteAdeleRing R K)) *ᵥ u') i - v i ∈ integralAdeles R K} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i ↦ (isClosed_integralAdeles R K).preimage
      (((continuous_apply i).comp (continuous_const.matrix_mulVec continuous_id)).sub
        continuous_const)
  have hmem := mem_of_forall_torsionClass_mem g (S := {Submodule.Quotient.mk ∘ u}) hP
    (fun y hy ↦ fun i ↦ by
      have h1 : h.torsionClass y = h.torsionClass y₀ :=
        hT' ((hgh y).symm.trans (by rw [hy, ← hy₀, hgh]))
      have h2 := congrFun h1 i
      rw [torsionClass_apply, torsionClass_apply, Submodule.Quotient.eq] at h2
      rwa [Units.val_mul, ← mulVec_mulVec, mulVec_inv_mulVec]) rfl
  have hcls : Submodule.Quotient.mk ∘ ((↑(h⁻¹ * g) : Matrix n n (FiniteAdeleRing R K)) *ᵥ u) =
      h.torsionClass y₀ :=
    funext fun i ↦ by
      rw [torsionClass_apply]
      exact (Submodule.Quotient.eq _).2 (hmem i)
  rw [hcls, ← hgh, hy₀]

/-- The `R`-module `Kⁿ ∩ g Ôⁿ` of `g ∈ GL_n(𝔸_f)`: the vectors whose torsion class under `g`
vanishes. -/
def frameLattice (g : GL n (FiniteAdeleRing R K)) : Submodule R (n → K) :=
  LinearMap.ker g.torsionClass

/-- The torsion class of `y` vanishes exactly when `y ∈ Kⁿ ∩ g Ôⁿ`. -/
@[simp]
theorem torsionClass_eq_zero_iff {g : GL n (FiniteAdeleRing R K)} {y : n → K} :
    g.torsionClass y = 0 ↔ y ∈ g.frameLattice :=
  LinearMap.mem_ker.symm

/-- The torsion class induces an `R`-linear isomorphism `Kⁿ ⧸ (Kⁿ ∩ g Ôⁿ) ≃ (𝔸_f/Ô)ⁿ`. -/
def torsionClassEquiv (g : GL n (FiniteAdeleRing R K)) :
    ((n → K) ⧸ g.frameLattice) ≃ₗ[R] n → AdeleQuotient R K :=
  g.torsionClass.quotKerEquivOfSurjective g.torsionClass_surjective

@[simp]
theorem torsionClassEquiv_mk (g : GL n (FiniteAdeleRing R K)) (y : n → K) :
    g.torsionClassEquiv (Submodule.Quotient.mk y) = g.torsionClass y :=
  LinearMap.quotKerEquivOfSurjective_apply_mk _ _ _

/-- **Change of rational basis**: for `z ∈ GL_n(K)` with diagonal image `ι(z) ∈ GL_n(𝔸_f)`,
`[z y]_{ι(z) g} = [y]_g`. -/
theorem torsionClass_map_mul_mulVec (z : GL n K) (g : GL n (FiniteAdeleRing R K)) (y : n → K) :
    (map (algebraMap K (FiniteAdeleRing R K)) z * g).torsionClass ((z : Matrix n n K) *ᵥ y) =
      g.torsionClass y := by
  have hz : (fun j ↦ algebraMap K (FiniteAdeleRing R K) (((z : Matrix n n K) *ᵥ y) j)) =
      (map (algebraMap K (FiniteAdeleRing R K)) z : Matrix n n (FiniteAdeleRing R K)) *ᵥ
        fun j ↦ algebraMap K (FiniteAdeleRing R K) (y j) :=
    funext fun j ↦ RingHom.map_mulVec _ _ _ j
  ext i
  rw [torsionClass_apply, torsionClass_apply, _root_.mul_inv_rev, Units.val_mul,
    ← mulVec_mulVec, hz, inv_mulVec_mulVec]

/-- **Change of rational basis for frame lattices**: for `z ∈ GL_n(K)`,
`z y ∈ Kⁿ ∩ ι(z) g Ôⁿ` exactly when `y ∈ Kⁿ ∩ g Ôⁿ`. -/
theorem mulVec_mem_frameLattice_map_mul_iff (z : GL n K) (g : GL n (FiniteAdeleRing R K))
    {y : n → K} :
    (z : Matrix n n K) *ᵥ y ∈ (map (algebraMap K (FiniteAdeleRing R K)) z * g).frameLattice ↔
      y ∈ g.frameLattice := by
  rw [← torsionClass_eq_zero_iff, ← torsionClass_eq_zero_iff, torsionClass_map_mul_mulVec]

/-- `y` lies in `Kⁿ ∩ g Ôⁿ` exactly when `g⁻¹ y` is integral. -/
theorem mem_frameLattice_iff {g : GL n (FiniteAdeleRing R K)} {y : n → K} :
    y ∈ g.frameLattice ↔ ∀ i, ((↑g⁻¹ : Matrix n n (FiniteAdeleRing R K)) *ᵥ
      fun j ↦ algebraMap K _ (y j)) i ∈ integralAdeles R K := by
  simp only [frameLattice, LinearMap.mem_ker, funext_iff, torsionClass_apply, Pi.zero_apply,
    Submodule.Quotient.mk_eq_zero, Subalgebra.mem_toSubmodule]

/-- **Matrices carrying one frame lattice into another**: if `z ∈ M_n(K)` and `g'⁻¹ ι(z) g` has
integral entries, then `z` carries `Kⁿ ∩ g Ôⁿ` into `Kⁿ ∩ g' Ôⁿ`, as
`g'⁻¹ (z y) = (g'⁻¹ ι(z) g) (g⁻¹ y)`. -/
theorem mulVec_mem_frameLattice {g g' : GL n (FiniteAdeleRing R K)} {z : Matrix n n K}
    (hz : ∀ i j, ((↑g'⁻¹ : Matrix n n (FiniteAdeleRing R K)) *
      z.map (algebraMap K (FiniteAdeleRing R K)) * (↑g : Matrix n n (FiniteAdeleRing R K))) i j ∈
        integralAdeles R K)
    {y : n → K} (hy : y ∈ g.frameLattice) : z *ᵥ y ∈ g'.frameLattice := by
  rw [mem_frameLattice_iff] at hy ⊢
  intro i
  set v : n → FiniteAdeleRing R K := fun j ↦ algebraMap K _ (y j)
  have hv : v = (↑g : Matrix n n (FiniteAdeleRing R K)) *ᵥ
      (↑g⁻¹ : Matrix n n (FiniteAdeleRing R K)) *ᵥ v := by
    simp
  have h : (fun j ↦ algebraMap K (FiniteAdeleRing R K) ((z *ᵥ y) j)) =
      z.map (algebraMap K (FiniteAdeleRing R K)) *ᵥ v :=
    funext fun j ↦ RingHom.map_mulVec _ _ _ j
  rw [h, hv, mulVec_mulVec, mulVec_mulVec]
  exact Subalgebra.sum_mem _ fun j _ ↦ Subalgebra.mul_mem _ (hz i j) (hy j)

/-- **Frame lattices grow under integral right multiplication**: if `h⁻¹` has integral entries,
then `h⁻¹ Ôⁿ ⊆ Ôⁿ`, so `Kⁿ ∩ g Ôⁿ ⊆ Kⁿ ∩ g h Ôⁿ`. -/
theorem frameLattice_le_frameLattice_mul {g h : GL n (FiniteAdeleRing R K)}
    (hh : ∀ i j, (↑h⁻¹ : Matrix n n (FiniteAdeleRing R K)) i j ∈ integralAdeles R K) :
    g.frameLattice ≤ (g * h).frameLattice := fun y hy ↦ by
  have e : (↑(g * h)⁻¹ : Matrix n n (FiniteAdeleRing R K)) *
      (1 : Matrix n n K).map (algebraMap K (FiniteAdeleRing R K)) *
        (↑g : Matrix n n (FiniteAdeleRing R K)) = ↑h⁻¹ := by
    rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one, ← Units.val_mul,
      _root_.mul_inv_rev, inv_mul_cancel_right]
  have h1 := mulVec_mem_frameLattice (g' := g * h) (z := 1) (fun i j ↦ by rw [e]; exact hh i j) hy
  rwa [one_mulVec] at h1

/-- `y` lies in `Kⁿ ∩ g Ôⁿ` exactly when `y = g z` for an integral vector `z`. -/
theorem mem_frameLattice_iff_exists {g : GL n (FiniteAdeleRing R K)} {y : n → K} :
    y ∈ g.frameLattice ↔ ∃ z : n → FiniteAdeleRing R K, (∀ i, z i ∈ integralAdeles R K) ∧
      (fun j ↦ algebraMap K _ (y j)) = (↑g : Matrix n n (FiniteAdeleRing R K)) *ᵥ z := by
  rw [mem_frameLattice_iff]
  refine ⟨fun hy ↦ ⟨_, hy, ?_⟩, fun ⟨z, hz, hyz⟩ ↦ ?_⟩
  · -- `g (g⁻¹ v) = v` is the cancellation for `g⁻¹`
    have h := inv_mulVec_mulVec g⁻¹ fun j ↦ algebraMap K (FiniteAdeleRing R K) (y j)
    rw [inv_inv] at h
    exact h.symm
  · rwa [hyz, inv_mulVec_mulVec]

/-- `Kⁿ ∩ g Ôⁿ` is a finitely generated `R`-module: it lies in `d⁻¹ Rⁿ` when `d · g` is
integral. -/
theorem fg_frameLattice (g : GL n (FiniteAdeleRing R K)) : g.frameLattice.FG := by
  obtain ⟨d, hd0, hd⟩ := exists_mem_nonZeroDivisors_forall_mul_mem_integralAdeles
    fun p : n × n ↦ (↑g : Matrix n n (FiniteAdeleRing R K)) p.1 p.2
  let f : (n → K) →ₗ[R] n → K := LinearMap.lsmul R (n → K) d
  have hf : Function.Injective f := fun _ _ h ↦
    smul_right_injective (n → K) (nonZeroDivisors.ne_zero hd0) h
  refine Submodule.fg_of_fg_map_injective f hf (Submodule.FG.of_le
    ((Module.Finite.fg_top (R := R) (M := n → R)).map ((Algebra.linearMap R K).compLeft n)) ?_)
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨z, hz, hyz⟩ := mem_frameLattice_iff_exists.mp hy
  have hint (i : n) : algebraMap K (FiniteAdeleRing R K) (d • y i) ∈ integralAdeles R K := by
    have hyi : algebraMap K (FiniteAdeleRing R K) (y i) = (↑g *ᵥ z) i := congrFun hyz i
    rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply, hyi, ← Algebra.smul_def,
      ← Pi.smul_apply]
    exact smul_mulVec_mem_integralAdeles (fun i j ↦ hd (i, j)) hz i
  choose r hr using fun i ↦ (algebraMap_mem_integralAdeles_iff _).mp (hint i)
  exact ⟨r, Submodule.mem_top, funext fun i ↦ hr i⟩

/-- `Kⁿ ∩ g Ôⁿ` is a finite `R`-module (`fg_frameLattice`). Over the ring of integers of a number
field this is the hypothesis under which the mixed image of `Kⁿ ∩ g Ôⁿ` is discrete
(`Submodule.isZLattice_mixedImage`). -/
instance (g : GL n (FiniteAdeleRing R K)) : Module.Finite R g.frameLattice :=
  Module.Finite.iff_fg.mpr g.fg_frameLattice

/-- `Kⁿ ∩ g Ôⁿ` spans `Kⁿ` over `K`: it contains `d Rⁿ` when `d · g⁻¹` is integral. -/
theorem span_frameLattice_eq_top (g : GL n (FiniteAdeleRing R K)) :
    Submodule.span K (g.frameLattice : Set (n → K)) = ⊤ := by
  obtain ⟨d, hd0, hd⟩ := exists_mem_nonZeroDivisors_forall_mul_mem_integralAdeles
    fun p : n × n ↦ (↑g⁻¹ : Matrix n n (FiniteAdeleRing R K)) p.1 p.2
  have hne : algebraMap R K d ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hd0
  have hmem (j : n) : Pi.single j (algebraMap R K d) ∈ g.frameLattice := by
    rw [mem_frameLattice_iff]
    intro i
    rw [algebraMap_comp_single, ← IsScalarTower.algebraMap_apply, mulVec_single, Pi.smul_apply,
      col_apply, op_smul_eq_mul]
    exact hd (i, j)
  rw [eq_top_iff, ← (Pi.basisFun K n).span_eq, Submodule.span_le]
  rintro _ ⟨j, rfl⟩
  have : Pi.basisFun K n j = (algebraMap R K d)⁻¹ • Pi.single j (algebraMap R K d) := by
    rw [Pi.basisFun_apply, ← Pi.single_smul', smul_eq_mul, inv_mul_cancel₀ hne]
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (hmem j))

end Matrix.GeneralLinearGroup
