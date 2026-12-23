/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.TensorProduct.Maps
public import TauCeti.RingTheory.HahnSeries.Map

-- Proof-only: integer support bounds and independent families.
import Mathlib.Data.Int.Interval
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import TauCeti.LinearAlgebra.LinearIndependent.Sequence

/-!
# Scalar extension and module-valued Hahn series

The canonical map `R⟦Γ⟧ ⊗[R] V → HahnModule Γ R V` sends `f ⊗ v` to the series with
coefficients `f.coeff g • v`, or equivalently to `f` times the constant series `v`.
For a finite free coefficient module this is an isomorphism over `R⟦Γ⟧`: expansion in any
finite basis of `V` writes a module-valued series as a finite sum of scalar series times
constant basis vectors. The map itself is independent of that basis.

In particular, for a finite-dimensional vector space `V` over a field `K`, this identifies
`K((t)) ⊗[K] V` with `V((t))` on Mathlib's `HahnModule ℤ K V` carrier, with its convolution
action of scalar Laurent series. This supplies the scalar-extension interpretation of
module-valued Laurent series used in residue duality.

In arbitrary dimension the comparison is injective for free coefficients. Over a field its
image consists exactly of series whose coefficients lie in a single finite-dimensional
subspace. For integer exponents and free coefficients over a commutative ring, it
is surjective if and only if the coefficient module is finitely generated (equivalently,
finite-dimensional over a field): a series with an independent sequence of coefficients cannot
be a finite sum of scalar series times vectors. This distinguishes tensor currents from their
coefficientwise completion.

For a finitely presented coefficient module the comparison is again an isomorphism
(`HahnModule.tensorProductToHahnModule_bijective`). When the coefficient module is a commutative
`R`-algebra `S`, it is a homomorphism of `S`-algebras `S ⊗[R] R⟦Γ⟧ → S⟦Γ⟧`
(`HahnSeries.baseChangeAlgHom`), so Hahn series commute with finitely presented extension of the
coefficient ring (`HahnSeries.baseChangeAlgEquiv`).

## References

* E. Frenkel, *Langlands Correspondence for Loop Groups*, §1.3.1, for tensor currents and
  the finite-dimensional comparison.
-/

public section

noncomputable section

open TensorProduct HahnSeries

namespace HahnModule

variable {Γ R V : Type*} [AddCommMonoid Γ] [PartialOrder Γ]
  [IsOrderedCancelAddMonoid Γ]

variable [CommSemiring R] [AddCommMonoid V] [Module R V]

variable (R Γ V) in
/-- The canonical scalar-extension map to module-valued Hahn series, sending `f ⊗ v` to
`f` times the constant series `v`. -/
def tensorProductToHahnModule :
    HahnSeries Γ R ⊗[R] V →ₗ[HahnSeries Γ R] HahnModule Γ R V :=
  TensorProduct.AlgebraTensorModule.lift
    { toFun := fun f ↦
        { toFun := fun v ↦ f • of R (single 0 v)
          map_add' := fun v w ↦ by rw [single_add, of_add, smul_add]
          map_smul' := fun r v ↦ by
            apply HahnModule.ext
            funext g
            simp only [coeff_smul_single_zero, RingHom.id_apply, of_symm_smul',
              HahnSeries.coeff_smul]
            exact (smul_comm r (f.coeff g) v).symm }
      map_add' := fun f h ↦
        LinearMap.ext fun v ↦ _root_.add_smul f h (of R (single 0 v))
      map_smul' := fun f h ↦ LinearMap.ext fun v ↦ mul_smul f h (of R (single 0 v)) }

/-- The scalar-extension map on a pure tensor is multiplication by a constant series. -/
@[simp]
theorem tensorProductToHahnModule_tmul (f : HahnSeries Γ R) (v : V) :
    tensorProductToHahnModule Γ R V (f ⊗ₜ[R] v) = f • of R (single 0 v) :=
  (rfl)

/-- Scalar extension commutes with linear maps on the coefficient module, coefficient by
coefficient. No finiteness assumption is needed for this naturality identity. -/
theorem coeff_tensorProductToHahnModule_map {W : Type*} [AddCommMonoid W] [Module R W]
    (ℓ : V →ₗ[R] W) (z : HahnSeries Γ R ⊗[R] V) (g : Γ) :
    ((of R).symm (tensorProductToHahnModule Γ R W
      (TensorProduct.map (.id : HahnSeries Γ R →ₗ[R] _) ℓ z))).coeff g =
      ℓ (((of R).symm (tensorProductToHahnModule Γ R V z)).coeff g) := by
  induction z using TensorProduct.inductionOn with
  | tmul f v => simp
  | add z w hz hw => simp [hz, hw]

/-- A finite basis expands a module-valued Hahn series into scalar coordinate series times
constant basis vectors. -/
theorem sum_map_coord_smul_single {ι : Type*} [Fintype ι] (b : Module.Basis ι R V)
    (x : HahnModule Γ R V) :
    ∑ i, ((of R).symm x).map (b.coord i) • of R (single 0 (b i)) = x := by
  apply HahnModule.ext
  funext g
  -- Use the bundled linear equivalence so `map_sum` distributes the inverse of `of`.
  rw [← ofLinearEquiv_symm_apply]
  simp only [map_sum, ofLinearEquiv_symm_apply, coeff_sum, coeff_smul_single_zero, map_coeff,
    Module.Basis.coord_apply]
  exact b.sum_repr _

/-- The scalar-extension map is bijective whenever the coefficient module has a finite basis. -/
theorem tensorProductToHahnModule_bijective_of_basis {ι : Type*} [Finite ι]
    (b : Module.Basis ι R V) : Function.Bijective (tensorProductToHahnModule Γ R V) := by
  classical
  let := Fintype.ofFinite ι
  let inv : HahnModule Γ R V →+ HahnSeries Γ R ⊗[R] V :=
    ∑ i, { toFun := fun x ↦ ((of R).symm x).map (b.coord i) ⊗ₜ[R] b i
           map_zero' := by
             rw [of_symm_zero, show (0 : HahnSeries Γ V).map (b.coord i) = 0 by ext; simp,
               zero_tmul]
           map_add' := fun x y ↦ by
             rw [of_symm_add, ← add_tmul]
             congr 1
             exact HahnSeries.map_add (b.coord i).toAddMonoidHom }
  have right : Function.RightInverse inv (tensorProductToHahnModule Γ R V) := by
    intro x
    simp only [inv, sum_apply, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
      map_sum, tensorProductToHahnModule_tmul]
    exact sum_map_coord_smul_single b x
  have left : Function.LeftInverse inv (tensorProductToHahnModule Γ R V) := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul f v =>
      have hc (i : ι) :
          ((of R).symm (tensorProductToHahnModule Γ R V (f ⊗ₜ[R] v))).map (b.coord i) =
            b.repr v i • f := by
        ext g
        simp [smul_eq_mul, mul_comm]
      simp only [inv, sum_apply, AddMonoidHom.coe_mk, ZeroHom.coe_mk, hc,
        smul_tmul, ← tmul_sum, b.sum_repr]
    | add z w hz hw => simp only [map_add, hz, hw]
  exact ⟨left.injective, right.surjective⟩

variable (R Γ V) in
/-- Finite free coefficient modules commute with scalar extension to Hahn series. In
particular this is `K((t)) ⊗[K] V ≃ V((t))` for finite-dimensional `V`. -/
def tensorProductEquiv [Module.Free R V] [Module.Finite R V] :
    HahnSeries Γ R ⊗[R] V ≃ₗ[HahnSeries Γ R] HahnModule Γ R V :=
  LinearEquiv.ofBijective (tensorProductToHahnModule Γ R V)
    (tensorProductToHahnModule_bijective_of_basis (Module.Free.chooseBasis R V))

/-- The equivalence has the canonical scalar-extension map as its forward map. -/
@[simp]
theorem tensorProductEquiv_apply [Module.Free R V] [Module.Finite R V]
    (z : HahnSeries Γ R ⊗[R] V) :
    tensorProductEquiv Γ R V z = tensorProductToHahnModule Γ R V z :=
  (rfl)

/-- In any finite basis, the inverse comparison is the sum of the scalar coordinate series
tensored with the corresponding basis vectors. -/
theorem tensorProductEquiv_symm_apply [Module.Free R V] [Module.Finite R V]
    {ι : Type*} [Fintype ι] (b : Module.Basis ι R V) (x : HahnModule Γ R V) :
    (tensorProductEquiv Γ R V).symm x =
      ∑ i, ((of R).symm x).map (b.coord i) ⊗ₜ[R] b i := by
  apply (tensorProductEquiv Γ R V).injective
  rw [LinearEquiv.apply_symm_apply, tensorProductEquiv_apply, map_sum]
  simp only [tensorProductToHahnModule_tmul]
  exact (sum_map_coord_smul_single b x).symm

/-- The inverse comparison sends a vector-valued monomial to a pure tensor. -/
@[simp]
theorem tensorProductEquiv_symm_single [Module.Free R V] [Module.Finite R V]
    (g : Γ) (v : V) :
    (tensorProductEquiv Γ R V).symm (of R (single g v)) = single g 1 ⊗ₜ[R] v := by
  apply (tensorProductEquiv Γ R V).injective
  simp

/-- Over a finitely generated coefficient module, every module-valued Hahn series is a finite sum
of scalar series times constant vectors. -/
theorem exists_sum_smul_single_zero [Module.Finite R V] (x : HahnModule Γ R V) :
    ∃ (s : Finset V) (a : V → HahnSeries Γ R),
      ∑ v ∈ s, a v • of R (single 0 v) = x := by
  classical
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := R) (M := V)
  have hex (g : Γ) : ∃ c : V → R, ∑ v ∈ s, c v • v = ((of R).symm x).coeff g := by
    have : ((of R).symm x).coeff g ∈ Submodule.span R (s : Set V) := by
      rw [hs]; trivial
    obtain ⟨c, -, hc⟩ := Submodule.mem_span_finset.mp this
    exact ⟨c, hc⟩
  choose c hc using hex
  refine ⟨s, fun v ↦ ⟨fun g ↦ if g ∈ ((of R).symm x).support then c g v else 0,
    ((of R).symm x).isPWO_support.mono (by intro g hg; by_contra h; exact hg (by simp [h]))⟩, ?_⟩
  apply HahnModule.ext
  funext g
  rw [← ofLinearEquiv_symm_apply]
  simp only [map_sum, ofLinearEquiv_symm_apply, coeff_sum, coeff_smul_single_zero]
  by_cases hg : g ∈ ((of R).symm x).support
  · simp [hg, hc g]
  · simp only [HahnSeries.mem_support, not_not] at hg
    simp [hg]

/-- The scalar-extension map is surjective for finitely generated coefficient modules. -/
theorem tensorProductToHahnModule_surjective [Module.Finite R V] :
    Function.Surjective (tensorProductToHahnModule Γ R V) := fun x ↦ by
  obtain ⟨s, a, rfl⟩ := exists_sum_smul_single_zero x
  exact ⟨∑ v ∈ s, a v ⊗ₜ v, by simp only [map_sum, tensorProductToHahnModule_tmul]⟩

/-- For finitely generated coefficients, linear maps on module-valued Hahn series are determined
by scalar series times constant vectors. -/
theorem _root_.TauCeti.HahnModule.linearMap_ext_smul_single_zero [Module.Finite R V]
    {M : Type*} [AddCommMonoid M] [Module R M]
    {f g : HahnModule Γ R V →ₗ[R] M}
    (h : ∀ (a : HahnSeries Γ R) (v : V), f (a • of R (single 0 v)) =
      g (a • of R (single 0 v))) : f = g := by
  ext x
  obtain ⟨s, a, rfl⟩ := exists_sum_smul_single_zero x
  simp only [map_sum, h]

/-- In any basis of the coefficient module, scalar-series coordinates agree with the
coordinates of the coefficients of the scalar-extension comparison. -/
theorem coeff_equivFinsuppOfBasisRight {ι : Type*} [DecidableEq ι]
    (b : Module.Basis ι R V) (z : HahnSeries Γ R ⊗[R] V) (i : ι) (g : Γ) :
    (TensorProduct.equivFinsuppOfBasisRight b z i).coeff g =
      b.repr (((of R).symm (tensorProductToHahnModule Γ R V z)).coeff g) i := by
  induction z using TensorProduct.inductionOn with
  | tmul f v => simp [mul_comm]
  | add z w hz hw => simp [hz, hw]

/-- The scalar-extension comparison is injective for free coefficient modules, without any
finiteness assumption on a basis. -/
theorem tensorProductToHahnModule_injective [Module.Free R V] :
    Function.Injective (tensorProductToHahnModule Γ R V) := by
  classical
  let b := Module.Free.chooseBasis R V
  intro z w h
  apply (TensorProduct.equivFinsuppOfBasisRight b).injective
  ext i g
  simp only [coeff_equivFinsuppOfBasisRight, h]

/-- All coefficients of a tensor current lie in one finitely generated submodule. This is the
finite-rank obstruction to representing arbitrary vector-valued series by tensor currents. -/
theorem exists_fg_coeff_tensorProductToHahnModule (z : HahnSeries Γ R ⊗[R] V) :
    ∃ S : Submodule R V, S.FG ∧
      ∀ g, ((of R).symm (tensorProductToHahnModule Γ R V z)).coeff g ∈ S := by
  induction z using TensorProduct.inductionOn with
  | tmul f v =>
    refine ⟨R ∙ v, Submodule.fg_span_singleton v, fun g ↦ ?_⟩
    simpa using Submodule.smul_mem (R ∙ v) (f.coeff g) (Submodule.mem_span_singleton_self v)
  | add z w hz hw =>
    obtain ⟨S, hS, hz⟩ := hz
    obtain ⟨T, hT, hw⟩ := hw
    refine ⟨S ⊔ T, hS.sup hT, fun g ↦ ?_⟩
    simpa using Submodule.add_mem_sup (hz g) (hw g)

end HahnModule

namespace HahnModule

section Field

variable {Γ K V : Type*} [AddCommMonoid Γ] [PartialOrder Γ]
  [IsOrderedCancelAddMonoid Γ] [Field K] [AddCommGroup V] [Module K V]

/-- A vector-valued Hahn series comes from scalar extension exactly when all its coefficients
lie in a single finite-dimensional subspace. -/
theorem mem_range_tensorProductToHahnModule_iff (x : HahnModule Γ K V) :
    x ∈ Set.range (tensorProductToHahnModule Γ K V) ↔
      ∃ S : Submodule K V, FiniteDimensional K S ∧
        ∀ g, ((of K).symm x).coeff g ∈ S := by
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨S, hS, hz⟩ := exists_fg_coeff_tensorProductToHahnModule z
    exact ⟨S, (Submodule.fg_iff_finiteDimensional S).mp hS, hz⟩
  · rintro ⟨S, hS, hx⟩
    let := hS
    let y : HahnSeries Γ S :=
      { coeff := fun g ↦ ⟨((of K).symm x).coeff g, hx g⟩
        isPWO_support' := ((of K).symm x).isPWO_support.mono (by
          intro g hg
          simpa only [Function.mem_support, HahnSeries.mem_support, ne_eq, Subtype.ext_iff,
            ZeroMemClass.coe_zero]
            using hg) }
    obtain ⟨z, hz⟩ := (tensorProductEquiv Γ K S).surjective (of K y)
    refine ⟨TensorProduct.map (.id : HahnSeries Γ K →ₗ[K] _) S.subtype z, ?_⟩
    apply HahnModule.ext
    funext g
    rw [coeff_tensorProductToHahnModule_map, ← tensorProductEquiv_apply, hz]
    simp [y]

end Field

section Ring

variable {Γ R V : Type*} [AddCommMonoid Γ] [PartialOrder Γ]
  [IsOrderedCancelAddMonoid Γ] [CommRing R] [Nontrivial R] [AddCommGroup V] [Module R V]

omit [Nontrivial R] in
/-- **Finitely presented coefficient modules commute with scalar extension to Hahn series.** -/
theorem tensorProductToHahnModule_bijective [Module.FinitePresentation R V] :
    Function.Bijective (tensorProductToHahnModule Γ R V) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun z hz ↦ ?_, tensorProductToHahnModule_surjective⟩
  obtain ⟨n, m, f, g, hf, hfg⟩ := Module.FinitePresentation.exists_fin' R V
  have hexact := lTensor_exact (HahnSeries Γ R) hfg hf
  obtain ⟨w, rfl⟩ := LinearMap.lTensor_surjective (HahnSeries Γ R) hf z
  -- The coefficients of the image of `w` are relations, so they lift to a series of `Rᵐ`.
  have hw (i : Γ) : f (((of R).symm (tensorProductToHahnModule Γ R _ w)).coeff i) = 0 := by
    rw [← coeff_tensorProductToHahnModule_map, ← LinearMap.lTensor_def, hz, of_symm_zero,
      HahnSeries.coeff_zero]
  choose c hc using fun i ↦ (hfg _).1 (hw i)
  set x := (of R).symm (tensorProductToHahnModule Γ R _ w)
  classical
  let y : HahnSeries Γ (Fin m → R) :=
    { coeff i := if i ∈ x.support then c i else 0
      isPWO_support' := x.isPWO_support.mono fun i hi ↦ by
        by_contra h
        exact Function.mem_support.1 hi (ite_eq_right h) }
  have hy (i : Γ) : g (y.coeff i) = x.coeff i := by
    by_cases hi : i ∈ x.support
    · simp only [y, ite_eq_left hi, hc]
    · simp only [y, ite_eq_right hi, map_zero]
      simpa [eq_comm] using hi
  obtain ⟨u, hu⟩ := tensorProductToHahnModule_surjective (of R y)
  refine (hexact w).2 ⟨u, tensorProductToHahnModule_injective <|
    HahnModule.ext _ _ (funext fun i ↦ ?_)⟩
  rw [LinearMap.lTensor_def, coeff_tensorProductToHahnModule_map, hu, Equiv.symm_apply_apply]
  exact hy i

/-- A series with an infinite independent family of coefficients is not a tensor current. -/
theorem notMem_range_tensorProductToHahnModule_of_linearIndependent
    {ι : Type*} [Infinite ι] (x : HahnModule Γ R V) (e : ι → Γ)
    (h : LinearIndependent R (fun i ↦ ((of R).symm x).coeff (e i))) :
    x ∉ Set.range (tensorProductToHahnModule Γ R V) := by
  rintro ⟨z, rfl⟩
  obtain ⟨S, hS, hz⟩ := exists_fg_coeff_tensorProductToHahnModule z
  let := Module.Finite.iff_fg.mpr hS
  exact Module.Finite.not_linearIndependent_of_infinite _ (h.codRestrict S fun i ↦ hz (e i))

omit [Nontrivial R] in
/-- For free coefficients over a commutative ring, scalar extension to Laurent series
is surjective exactly when the coefficient module is finitely generated. Over a field this is
finite-dimensionality, with no characteristic-zero hypothesis. -/
theorem tensorProductToHahnModule_int_surjective_iff [Module.Free R V] :
    Function.Surjective (tensorProductToHahnModule ℤ R V) ↔ Module.Finite R V := by
  classical
  rcases subsingleton_or_nontrivial R with hR | hR
  · have : Subsingleton V := Module.subsingleton R V
    exact iff_of_true (fun x ↦ ⟨0, HahnModule.ext _ _
      (funext fun _ ↦ Subsingleton.elim _ _)⟩) inferInstance
  constructor
  · intro hsurj
    by_contra hfinite
    obtain ⟨v, hv⟩ := Module.exists_linearIndependent_nat_of_not_finite hfinite
    let c : ℤ → V := fun n ↦ if 0 ≤ n then v n.toNat else 0
    have hc : BddBelow (Function.support c) := by
      refine ⟨0, fun n hn ↦ ?_⟩
      by_contra h
      exact hn (by simp [c, h])
    let x : HahnModule ℤ R V := of R (HahnSeries.ofSuppBddBelow c hc)
    have hx (n : ℕ) : ((of R).symm x).coeff (n : ℤ) = v n := by
      simp [x, c]
    have hli : LinearIndependent R (fun n : ℕ ↦ ((of R).symm x).coeff (n : ℤ)) := by
      simpa only [hx] using hv
    exact notMem_range_tensorProductToHahnModule_of_linearIndependent x
      (fun n : ℕ ↦ (n : ℤ)) hli (hsurj x)
  · intro h
    exact tensorProductToHahnModule_surjective

end Ring

end HahnModule

namespace HahnSeries

section BaseChange

variable (Γ R S : Type*) [AddCommMonoid Γ] [PartialOrder Γ] [IsOrderedCancelAddMonoid Γ]
  [CommSemiring R] [CommSemiring S] [Algebra R S]

/-- **Coefficient extension of Hahn series**: the `S`-algebra homomorphism
`S ⊗[R] R⟦Γ⟧ → S⟦Γ⟧` sending `s ⊗ f` to `s` times the series `f` with coefficients mapped to `S`.
It is an isomorphism when `S` is a finitely presented `R`-module
(`HahnSeries.baseChangeAlgEquiv`). -/
def baseChangeAlgHom : S ⊗[R] HahnSeries Γ R →ₐ[S] HahnSeries Γ S :=
  Algebra.TensorProduct.lift (Algebra.ofId S _) (mapAlgHom (Algebra.ofId R S))
    fun _ _ ↦ Commute.all _ _

variable {Γ R S}

@[simp]
theorem baseChangeAlgHom_tmul (s : S) (f : HahnSeries Γ R) :
    baseChangeAlgHom Γ R S (s ⊗ₜ f) = s • mapRingHom (algebraMap R S) f := by
  ext g
  simp [baseChangeAlgHom, Algebra.ofId_apply, ← Algebra.smul_def]

/-- Coefficient extension of Hahn series is the comparison map
`HahnModule.tensorProductToHahnModule` for the coefficient module `S`. -/
theorem baseChangeAlgHom_eq_tensorProductToHahnModule (z : S ⊗[R] HahnSeries Γ R) :
    baseChangeAlgHom Γ R S z = (HahnModule.of R).symm
      (HahnModule.tensorProductToHahnModule Γ R S (TensorProduct.comm R S _ z)) := by
  induction z using TensorProduct.inductionOn with
  | tmul s f =>
    ext g
    simp [Algebra.smul_def (R := R), mul_comm s]
  | add z w hz hw => rw [map_add, map_add, map_add, HahnModule.of_symm_add, hz, hw]

/-- Coefficient extension of Hahn series is surjective when `S` is a finite `R`-module. -/
theorem baseChangeAlgHom_surjective [Module.Finite R S] :
    Function.Surjective (baseChangeAlgHom Γ R S) := by
  rw [funext baseChangeAlgHom_eq_tensorProductToHahnModule]
  exact (HahnModule.of R).symm.surjective.comp
    (HahnModule.tensorProductToHahnModule_surjective.comp (TensorProduct.comm R S _).surjective)

end BaseChange

section BaseChangeEquiv

variable {Γ R S : Type*} [AddCommMonoid Γ] [PartialOrder Γ] [IsOrderedCancelAddMonoid Γ]
  [CommRing R] [CommRing S] [Algebra R S]

/-- Coefficient extension of Hahn series is bijective when `S` is a finitely presented
`R`-module. -/
theorem baseChangeAlgHom_bijective [Module.FinitePresentation R S] :
    Function.Bijective (baseChangeAlgHom Γ R S) := by
  rw [funext baseChangeAlgHom_eq_tensorProductToHahnModule]
  exact (HahnModule.of R).symm.bijective.comp
    (HahnModule.tensorProductToHahnModule_bijective.comp (TensorProduct.comm R S _).bijective)

variable (Γ R S) in
/-- **Hahn series commute with finitely presented coefficient extension**:
`S ⊗[R] R⟦Γ⟧ ≃ₐ[S] S⟦Γ⟧`. In particular `S ⊗[R] R((t)) ≃ S((t))`. -/
def baseChangeAlgEquiv [Module.FinitePresentation R S] :
    S ⊗[R] HahnSeries Γ R ≃ₐ[S] HahnSeries Γ S :=
  AlgEquiv.ofBijective (baseChangeAlgHom Γ R S) baseChangeAlgHom_bijective

@[simp]
theorem baseChangeAlgEquiv_apply [Module.FinitePresentation R S] (z : S ⊗[R] HahnSeries Γ R) :
    baseChangeAlgEquiv Γ R S z = baseChangeAlgHom Γ R S z :=
  (rfl)

@[simp]
theorem toAlgHom_baseChangeAlgEquiv [Module.FinitePresentation R S] :
    (baseChangeAlgEquiv Γ R S).toAlgHom = baseChangeAlgHom Γ R S :=
  AlgEquiv.toAlgHom_ofBijective _ _

@[simp]
theorem baseChangeAlgEquiv_symm_baseChangeAlgHom [Module.FinitePresentation R S]
    (z : S ⊗[R] HahnSeries Γ R) :
    (baseChangeAlgEquiv Γ R S).symm (baseChangeAlgHom Γ R S z) = z :=
  (baseChangeAlgEquiv Γ R S).symm_apply_apply z

/-- The inverse comparison sends a series with coefficients in the image of `R` to a pure
tensor. -/
@[simp]
theorem baseChangeAlgEquiv_symm_mapRingHom [Module.FinitePresentation R S] (f : HahnSeries Γ R) :
    (baseChangeAlgEquiv Γ R S).symm (mapRingHom (algebraMap R S) f) = 1 ⊗ₜ f := by
  rw [AlgEquiv.symm_apply_eq, baseChangeAlgEquiv_apply, baseChangeAlgHom_tmul, one_smul]

end BaseChangeEquiv

end HahnSeries
