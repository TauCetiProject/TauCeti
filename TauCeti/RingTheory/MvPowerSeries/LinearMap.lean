/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RingTheory.MvPowerSeries.PiTopology

import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
import TauCeti.RingTheory.MvPowerSeries.Basic

/-!
# Linear maps of finite free polynomial modules, read over power series

Let `f` be an `R[X_i : i ∈ σ]`-linear map between the finite free modules `ι →₀ R[X_i]` and
`κ →₀ R[X_i]`, with `ι` finite. Its matrix has polynomial entries `f (single x 1) y`, and the same
matrix, with its entries read as power series, defines an `R⟦X_i⟧`-linear map
`f.toMvPowerSeries` between the modules of functions `ι → R⟦X_i⟧` and `κ → R⟦X_i⟧`:

`(f.toMvPowerSeries c) y = ∑ x, f (single x 1) y * c x`

(`LinearMap.toMvPowerSeries_apply`). This is how the chain complexes of Heegaard Floer theory,
which are free over polynomial rings in the variables `U_i` and have polynomial matrices, are
completed over the power series rings `𝔽₂⟦U_i⟧`: a completed chain is an arbitrary function from
the generators to the power series ring, the direct product of the homogeneous pieces rather than
their direct sum.

**Extension.** On polynomial chains read as power series, `f.toMvPowerSeries` is `f`
(`LinearMap.toMvPowerSeries_coe`).

**Functoriality.** Reading over power series commutes with composition and preserves the
identity, zero and sums (`LinearMap.toMvPowerSeries_comp`, `LinearMap.toMvPowerSeries_id`,
`LinearMap.toMvPowerSeries_zero`, `LinearMap.toMvPowerSeries_add`), and it is injective
(`LinearMap.toMvPowerSeries_inj`). So every identity between composites of such maps, such as
`d ∘ d = 0` for a differential (`LinearMap.toMvPowerSeries_comp_self_eq_zero`) or `d' ∘ F = F ∘ d`
for a chain map (`LinearMap.toMvPowerSeries_comp_eq_comp_toMvPowerSeries`), holds over power
series exactly when it holds over polynomials. A polynomial chain is a cycle of the completed
map exactly when it is a cycle of `f` (`LinearMap.coe_mem_ker_toMvPowerSeries_iff`).

**Diagonal maps.** The map `x ↦ m(x) x` multiplying each generator by a polynomial becomes
multiplication of each coordinate by `m(x)` (`LinearMap.toMvPowerSeries_apply_of_map_single`),
which is injective when no `m(x)` vanishes and the coefficients have no zero divisors
(`LinearMap.toMvPowerSeries_injective_of_map_single`).

**Continuity.** For a topological coefficient semiring, with the product topology on power series
(`MvPowerSeries.WithPiTopology`), `f.toMvPowerSeries` is continuous
(`LinearMap.continuous_toMvPowerSeries`). Since polynomial chains are dense
(`MvPowerSeries.WithPiTopology.denseRange_coe_finsupp`), it is the only
continuous map that agrees with `f` on them when the coefficients are Hausdorff
(`LinearMap.eq_toMvPowerSeries_of_continuous`): it is the extension of `f` by continuity.

## Main definitions

* `LinearMap.toMvPowerSeries`: a linear map of finite free polynomial modules, with its matrix
  read over power series.

## Main results

* `LinearMap.toMvPowerSeries_coe`: it extends the polynomial map.
* `LinearMap.toMvPowerSeries_comp`, `LinearMap.toMvPowerSeries_inj`: it is functorial and
  injective, so identities between composites transfer in both directions.
* `LinearMap.continuous_toMvPowerSeries`, `LinearMap.eq_toMvPowerSeries_of_continuous`: it is the
  unique continuous extension of the polynomial map.
-/

public section

open MvPolynomial MvPowerSeries

namespace MvPowerSeries.WithPiTopology

open scoped MvPowerSeries.WithPiTopology

variable {σ R ι : Type*} [CommSemiring R] [TopologicalSpace R]

/-- **Polynomial chains are dense.** For finite `ι`, the finitely supported functions
`ι →₀ R[X_i]`, read coordinatewise as power series, are dense in `ι → R⟦X_i⟧` with the product
topology. -/
theorem denseRange_coe_finsupp [Finite ι] :
    DenseRange fun p : ι →₀ MvPolynomial σ R => fun x => (p x : MvPowerSeries σ R) := by
  have h := DenseRange.piMap fun _ : ι => denseRange_toMvPowerSeries (σ := σ) (R := R)
  have e : (fun p : ι →₀ MvPolynomial σ R => fun x => (p x : MvPowerSeries σ R)) =
      Pi.map (fun _ => MvPolynomial.toMvPowerSeries) ∘ Finsupp.equivFunOnFinite := by
    funext p x
    rw [Function.comp_apply, Pi.map_apply, Finsupp.equivFunOnFinite_apply]
  rw [DenseRange, e, Finsupp.equivFunOnFinite.surjective.range_comp]
  exact h

end MvPowerSeries.WithPiTopology

namespace LinearMap

variable {σ R : Type*} [CommSemiring R] {ι κ μ : Type*} [Fintype ι]

/-- A polynomial linear map between finite free modules, read over power series: the
`R⟦X_i⟧`-linear map between the modules of functions to `R⟦X_i⟧` whose matrix has the polynomial
entries `f (single x 1) y` of the matrix of `f`, read as power series
(`LinearMap.toMvPowerSeries_apply`). On polynomial chains it is `f`
(`LinearMap.toMvPowerSeries_coe`). -/
noncomputable def toMvPowerSeries
    (f : (ι →₀ MvPolynomial σ R) →ₗ[MvPolynomial σ R] κ →₀ MvPolynomial σ R) :
    (ι → MvPowerSeries σ R) →ₗ[MvPowerSeries σ R] κ → MvPowerSeries σ R :=
  (Matrix.of fun y x => (f (Finsupp.single x 1) y : MvPowerSeries σ R)).mulVecLin

variable (f : (ι →₀ MvPolynomial σ R) →ₗ[MvPolynomial σ R] κ →₀ MvPolynomial σ R)

/-- The coordinates of `f.toMvPowerSeries c`: the coordinate at `y` is the sum over `x` of the
entry `f (single x 1) y` of the matrix of `f` times the coordinate of `c` at `x`. -/
theorem toMvPowerSeries_apply (c : ι → MvPowerSeries σ R) (y : κ) :
    f.toMvPowerSeries c y = ∑ x, (f (Finsupp.single x 1) y : MvPowerSeries σ R) * c x := by
  simp only [toMvPowerSeries, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply]

/-- **Reading over power series extends the polynomial map.** On a polynomial chain, read as a
function to power series, `f.toMvPowerSeries` is `f`. -/
@[simp]
theorem toMvPowerSeries_coe (p : ι →₀ MvPolynomial σ R) :
    f.toMvPowerSeries (fun x => (p x : MvPowerSeries σ R)) =
      fun y => (f p y : MvPowerSeries σ R) := by
  funext y
  conv_rhs => rw [← Finsupp.univ_sum_single p]
  simp only [toMvPowerSeries_apply, map_sum, ← Finsupp.smul_single_one _ (p _), map_smul]
  simp [← coeToMvPowerSeries.ringHom_apply, mul_comm]

/-- `f.toMvPowerSeries` sends the basis vector at `x` to the column of the matrix of `f` at `x`. -/
@[simp]
theorem toMvPowerSeries_pi_single [DecidableEq ι] (x : ι) :
    f.toMvPowerSeries (Pi.single x 1) =
      fun y => (f (Finsupp.single x 1) y : MvPowerSeries σ R) := by
  rw [← MvPolynomial.coe_one, ← coe_finsupp_single, toMvPowerSeries_coe]

/-- **Reading over power series commutes with composition.** -/
@[simp]
theorem toMvPowerSeries_comp [Fintype κ]
    (g : (κ →₀ MvPolynomial σ R) →ₗ[MvPolynomial σ R] μ →₀ MvPolynomial σ R) :
    (g ∘ₗ f).toMvPowerSeries = g.toMvPowerSeries ∘ₗ f.toMvPowerSeries := by
  classical
  refine pi_ext' fun x => ext_ring ?_
  simp only [comp_apply, coe_single, toMvPowerSeries_pi_single, toMvPowerSeries_coe]

/-- **Reading over power series preserves the identity.** -/
@[simp]
theorem toMvPowerSeries_id :
    (id : (ι →₀ MvPolynomial σ R) →ₗ[MvPolynomial σ R] ι →₀ MvPolynomial σ R).toMvPowerSeries =
      id := by
  classical
  refine pi_ext' fun x => ext_ring ?_
  simp only [comp_apply, coe_single, id_apply, toMvPowerSeries_pi_single, coe_finsupp_single,
    MvPolynomial.coe_one]

/-- Reading over power series sends the zero map to the zero map. -/
@[simp]
theorem toMvPowerSeries_zero :
    (0 : (ι →₀ MvPolynomial σ R) →ₗ[MvPolynomial σ R] κ →₀ MvPolynomial σ R).toMvPowerSeries =
      0 :=
  LinearMap.ext fun c => funext fun y => by simp [toMvPowerSeries_apply]

/-- Reading over power series is additive. -/
@[simp]
theorem toMvPowerSeries_add
    (g : (ι →₀ MvPolynomial σ R) →ₗ[MvPolynomial σ R] κ →₀ MvPolynomial σ R) :
    (f + g).toMvPowerSeries = f.toMvPowerSeries + g.toMvPowerSeries :=
  LinearMap.ext fun c => funext fun y => by
    simp [toMvPowerSeries_apply, add_mul, Finset.sum_add_distrib]

/-- **Reading over power series is injective.** A polynomial linear map is determined by its
matrix, whose entries are recovered from the power series ones. -/
theorem toMvPowerSeries_injective :
    Function.Injective (toMvPowerSeries (σ := σ) (R := R) (ι := ι) (κ := κ)) := by
  classical
  intro f g h
  refine Finsupp.lhom_ext' fun x => ext_ring <| Finsupp.ext fun y => ?_
  have := congr($h (Pi.single x 1) y)
  rw [toMvPowerSeries_pi_single, toMvPowerSeries_pi_single] at this
  simpa using MvPolynomial.coe_injective (σ := σ) (R := R) this

/-- Two polynomial linear maps agree over power series exactly when they agree. -/
@[simp]
theorem toMvPowerSeries_inj
    {g : (ι →₀ MvPolynomial σ R) →ₗ[MvPolynomial σ R] κ →₀ MvPolynomial σ R} :
    f.toMvPowerSeries = g.toMvPowerSeries ↔ f = g :=
  toMvPowerSeries_injective.eq_iff

/-- A polynomial linear map vanishes over power series exactly when it vanishes. -/
@[simp]
theorem toMvPowerSeries_eq_zero_iff : f.toMvPowerSeries = 0 ↔ f = 0 := by
  rw [← toMvPowerSeries_zero, toMvPowerSeries_inj]

/-- A polynomial chain, read as a function to power series, lies in the kernel of
`f.toMvPowerSeries` exactly when it lies in the kernel of `f`. -/
theorem coe_mem_ker_toMvPowerSeries_iff {p : ι →₀ MvPolynomial σ R} :
    (fun x => (p x : MvPowerSeries σ R)) ∈ ker f.toMvPowerSeries ↔ p ∈ ker f := by
  rw [mem_ker, mem_ker, toMvPowerSeries_coe, funext_iff, Finsupp.ext_iff]
  simp

/-- A square-zero polynomial endomorphism stays square-zero over power series. -/
theorem toMvPowerSeries_comp_self_eq_zero
    {d : (ι →₀ MvPolynomial σ R) →ₗ[MvPolynomial σ R] ι →₀ MvPolynomial σ R} (hd : d ∘ₗ d = 0) :
    d.toMvPowerSeries ∘ₗ d.toMvPowerSeries = 0 := by
  rw [← toMvPowerSeries_comp, hd, toMvPowerSeries_zero]

variable {f} in
/-- A polynomial chain map stays a chain map over power series: if `f ∘ d = e ∘ f`, then the same
holds for the maps read over power series. -/
theorem toMvPowerSeries_comp_eq_comp_toMvPowerSeries [Fintype κ]
    {d : (ι →₀ MvPolynomial σ R) →ₗ[MvPolynomial σ R] ι →₀ MvPolynomial σ R}
    {e : (κ →₀ MvPolynomial σ R) →ₗ[MvPolynomial σ R] κ →₀ MvPolynomial σ R}
    (hf : f ∘ₗ d = e ∘ₗ f) :
    f.toMvPowerSeries ∘ₗ d.toMvPowerSeries = e.toMvPowerSeries ∘ₗ f.toMvPowerSeries := by
  rw [← toMvPowerSeries_comp, ← toMvPowerSeries_comp, hf]

/-! ### Diagonal maps -/

section Diagonal

variable {f : (ι →₀ MvPolynomial σ R) →ₗ[MvPolynomial σ R] ι →₀ MvPolynomial σ R}
  {m : ι → MvPolynomial σ R}

/-- **Diagonal maps.** A polynomial map multiplying each generator `x` by `m(x)` becomes, over
power series, multiplication of the coordinate at `x` by `m(x)`. -/
theorem toMvPowerSeries_apply_of_map_single
    (hf : ∀ x, f (Finsupp.single x 1) = Finsupp.single x (m x)) (c : ι → MvPowerSeries σ R) :
    f.toMvPowerSeries c = fun x => (m x : MvPowerSeries σ R) * c x := by
  classical
  funext y
  rw [toMvPowerSeries_apply, Finset.sum_eq_single y]
  · rw [hf, Finsupp.single_eq_same]
  · intro x _ hx
    rw [hf, Finsupp.single_eq_of_ne hx.symm, MvPolynomial.coe_zero, zero_mul]
  · exact fun h => absurd (Finset.mem_univ y) h

end Diagonal

/-- A polynomial map multiplying each generator by a nonzero polynomial stays injective over power
series, when the coefficients have no zero divisors. -/
theorem toMvPowerSeries_injective_of_map_single {R : Type*} [CommRing R] [NoZeroDivisors R]
    {f : (ι →₀ MvPolynomial σ R) →ₗ[MvPolynomial σ R] ι →₀ MvPolynomial σ R}
    {m : ι → MvPolynomial σ R} (hf : ∀ x, f (Finsupp.single x 1) = Finsupp.single x (m x))
    (hm : ∀ x, m x ≠ 0) : Function.Injective f.toMvPowerSeries := by
  intro c c' h
  funext x
  have := congr_fun h x
  simp only [toMvPowerSeries_apply_of_map_single hf] at this
  have h' : (m x : MvPowerSeries σ R) * (c x - c' x) = 0 := by rw [mul_sub, this, sub_self]
  exact sub_eq_zero.mp <| (mul_eq_zero.mp h').resolve_left <|
    MvPolynomial.coe_eq_zero_iff.not.mpr (hm x)

/-! ### Continuity -/

section Topology

open scoped MvPowerSeries.WithPiTopology

variable [TopologicalSpace R]

/-- **Continuity.** With the product topology on power series over a topological semiring, the
map `f.toMvPowerSeries` is continuous. -/
theorem continuous_toMvPowerSeries [IsTopologicalSemiring R] : Continuous f.toMvPowerSeries := by
  have := MvPowerSeries.WithPiTopology.instIsTopologicalSemiring σ R
  refine continuous_pi fun y => ?_
  simp_rw [toMvPowerSeries_apply]
  exact continuous_finsetSum _ fun x _ => continuous_const.mul (continuous_apply x)

/-- **Uniqueness of the continuous extension.** Over Hausdorff coefficients, a continuous map that
agrees with `f` on the polynomial chains is `f.toMvPowerSeries`. -/
theorem eq_toMvPowerSeries_of_continuous [IsTopologicalSemiring R] [T2Space R]
    {g : (ι → MvPowerSeries σ R) → κ → MvPowerSeries σ R} (hg : Continuous g)
    (h : ∀ p : ι →₀ MvPolynomial σ R,
      g (fun x => (p x : MvPowerSeries σ R)) = fun y => (f p y : MvPowerSeries σ R)) :
    g = f.toMvPowerSeries :=
  WithPiTopology.denseRange_coe_finsupp.equalizer hg (f.continuous_toMvPowerSeries) <|
    funext fun p => by
      rw [Function.comp_apply, Function.comp_apply, h, toMvPowerSeries_coe]

end Topology

end LinearMap
