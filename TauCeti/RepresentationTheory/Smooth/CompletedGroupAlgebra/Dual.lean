/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.CompletedGroupAlgebra
public import TauCeti.RepresentationTheory.Smooth.LocallyConstant
public import TauCeti.Topology.Algebra.Group.Profinite.CompletedGroupAlgebra.Antipode
public import TauCeti.Topology.Algebra.Group.Profinite.CompletedGroupAlgebra.LocallyConstant
import TauCeti.LinearAlgebra.Dual.RightAction
import TauCeti.RepresentationTheory.AsAlgebraHom
import TauCeti.RingTheory.MatlisDuality.Endomorphism
import TauCeti.Topology.Algebra.Group.LocallyConstant

/-!
# Duals of smooth representations as modules over the completed group algebra

Let `Γ` be a topological group and `ρ` a representation of `Γ` on an `R`-module `V` in which every
vector is fixed by an open normal subgroup, such as a smooth representation of a compact group. For
an `R`-module `E`, the dual `Hom_R(V, E)` is a module over the completed group algebra `R[[Γ]]`,
through the contragredient action: a group element `γ` sends `f` to `f ∘ ρ(γ⁻¹)`. For `R = 𝒪` the
integers of a finite extension `L` of `ℚ_p`, `E = L/𝒪` and `V` a smooth torsion representation,
this is the Pontryagin dual `V^∨` as a module over the Iwasawa algebra `𝒪[[Γ]]`.

Suppose that `Γ` is compact, with continuous multiplication. For `V` the locally constant functions
`Γ → E`, integration is then an `R[[Γ]]`-linear map from `R[[Γ]]` to this dual. For any smooth `ρ`,
the action on a functional `f` integrates the matrix coefficients `γ ↦ f (ρ γ⁻¹ v)`.

The main result is a criterion for a finite family of functionals `f i : V → E` to generate the
dual over `R[[Γ]]`, when `Γ` is compact, `ρ` is smooth, `R` is a complete Noetherian local ring and
`E` is an injective envelope of its residue field: the `f i` generate exactly when no nonzero vector
is killed by all the functionals `f i ∘ ρ(γ)`. Equivalently, the map from `V` to a finite power of
the space of locally constant functions `Γ → E` given by the `f i` is injective. This embedding into
a finite power, for a finitely generated dual, is used by Emerton in Part II, Proposition 2.1.9. No
topology on the dual is used.

## Main definitions

* `Representation.dualModuleOverCompletedGroupAlgebra ρ E`: the `R[[Γ]]`-module structure on
  `Hom_R(V, E)`.
* `Representation.IntertwiningMap.dualMapOverCompletedGroupAlgebra`: the `R[[Γ]]`-linear map of
  duals induced by an intertwining map.

## Main results

* `Representation.finite_linearMap_of_finite_dual_over_completedGroupAlgebra`: if the dual of `V` is
  finitely generated over `R[[Γ]]` and `E` is an injective `R`-module, then the dual of every
  submodule of `V^N`, for `N` open normal of finite index, is finitely generated over `R`.
* `TauCeti.completedGroupAlgebra.integral_mul`: for `Γ` compact, integration is `R[[Γ]]`-linear.
* `Representation.dualModuleOverCompletedGroupAlgebra_smul_apply_eq_integral`: for `Γ` compact
  and `ρ` smooth, the action of `x` on a functional `f` is integration of the matrix coefficients
  of `f` against `x`.
* `Representation.span_range_eq_top_iff_translates_separatePoints`: the criterion for generating the
  dual.

## References

* P. Colmez, G. Dospinescu, W. Nizioł, *Factorisation de la cohomologie étale p-adique de la tour
  de Drinfeld*, Forum Math. Pi 11 (2023), e16, §1.1.
* M. Emerton, *Ordinary parts of admissible representations of p-adic reductive groups I.
  Definition and first properties*, Astérisque 331 (2010), 355–402, §2.2.
* M. Emerton, *Ordinary parts of admissible representations of p-adic reductive groups II.
  Derived functors*, Astérisque 331 (2010), 403–459, Proposition 2.1.9.
-/

public section

open TauCeti

namespace Representation

universe u v

variable {R : Type u} [CommRing R] {Γ : Type*} [Group Γ] [TopologicalSpace Γ]
  {V W X : Type*} [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
  [AddCommGroup X] [Module R X]
  (ρ : Representation R Γ V) (σ : Representation R Γ W) (τ : Representation R Γ X)
  (E : Type v) [AddCommGroup E] [Module R E]

/-! ### The module structure on the dual -/

section Module

variable [HasOpenNormalInvariants ρ]

/-- **The dual of a representation over the completed group algebra.** If every vector of `ρ` is
fixed by an open normal subgroup, then `R[[Γ]]` acts on `Hom_R(V, E)` by the contragredient action:
`x • f` is `f` precomposed with the action of the antipode of `x`, so a group element `γ` sends `f`
to `f ∘ ρ γ⁻¹`. The structure depends on `ρ` and is not an instance; consumers introduce it with
`letI := ρ.dualModuleOverCompletedGroupAlgebra E`. -/
@[instance_reducible]
noncomputable def dualModuleOverCompletedGroupAlgebra :
    Module (completedGroupAlgebra R Γ) (V →ₗ[R] E) :=
  letI := ρ.completedGroupAlgebraModule
  haveI := ρ.isScalarTower_completedGroupAlgebraModule
  haveI : SMulCommClass (completedGroupAlgebra R Γ) R V := IsScalarTower.to_smulCommClass'
  Module.compHom (V →ₗ[R] E)
    ((linearMapOpAction R V E).comp (completedGroupAlgebra.antipode R Γ).toAlgHom.toRingHom)

variable {E}

/-- The action of `x` on a functional is precomposition with the action of its antipode. -/
@[simp]
theorem dualModuleOverCompletedGroupAlgebra_smul_apply (x : completedGroupAlgebra R Γ)
    (f : V →ₗ[R] E) (v : V) :
    letI := ρ.dualModuleOverCompletedGroupAlgebra E
    (x • f) v = f (ρ.completedSMul (completedGroupAlgebra.antipode R Γ x).unop v) :=
  letI := ρ.completedGroupAlgebraModule
  haveI := ρ.isScalarTower_completedGroupAlgebraModule
  haveI : SMulCommClass (completedGroupAlgebra R Γ) R V := IsScalarTower.to_smulCommClass'
  (linearMapOpAction_apply_apply R V E (completedGroupAlgebra.antipode R Γ x) f v).trans
    (congrArg f (ρ.completedGroupAlgebraModule_smul _ v))

/-- A group element `γ` acts on functionals by precomposition with `ρ γ⁻¹`. -/
theorem dualModuleOverCompletedGroupAlgebra_of_smul_apply (γ : Γ) (f : V →ₗ[R] E) (v : V) :
    letI := ρ.dualModuleOverCompletedGroupAlgebra E
    (completedGroupAlgebra.of R Γ γ • f) v = f (ρ γ⁻¹ v) := by
  rw [dualModuleOverCompletedGroupAlgebra_smul_apply, completedGroupAlgebra.antipode_of,
    MulOpposite.unop_op, completedSMul_of]

variable (E) in
/-- The `R[[Γ]]`-module structure on the dual is compatible with its `R`-module structure. -/
theorem isScalarTower_dualModuleOverCompletedGroupAlgebra :
    letI := ρ.dualModuleOverCompletedGroupAlgebra E
    IsScalarTower R (completedGroupAlgebra R Γ) (V →ₗ[R] E) :=
  letI := ρ.dualModuleOverCompletedGroupAlgebra E
  ⟨fun r x f ↦ LinearMap.ext fun v ↦ by
    simp [dualModuleOverCompletedGroupAlgebra_smul_apply, smul_completedSMul]⟩

/-- A scalar of `R` acts on functionals as a scalar. -/
@[simp]
theorem dualModuleOverCompletedGroupAlgebra_algebraMap_smul (r : R) (f : V →ₗ[R] E) :
    letI := ρ.dualModuleOverCompletedGroupAlgebra E
    algebraMap R (completedGroupAlgebra R Γ) r • f = r • f :=
  letI := ρ.dualModuleOverCompletedGroupAlgebra E
  haveI := ρ.isScalarTower_dualModuleOverCompletedGroupAlgebra E
  algebraMap_smul _ r f

/-- For a continuous homomorphism `g : Δ → Γ`, the algebra `R[[Δ]]` acts on the dual of the pullback
of `ρ` along `g` through the induced map `R[[Δ]] → R[[Γ]]`. -/
theorem dualModuleOverCompletedGroupAlgebra_comp_smul {Δ : Type*} [Group Δ] [TopologicalSpace Δ]
    (g : Δ →* Γ) (hg : Continuous g) (x : completedGroupAlgebra R Δ) (f : V →ₗ[R] E) :
    (haveI := HasOpenNormalInvariants.comp (ρ := ρ) hg;
      letI := dualModuleOverCompletedGroupAlgebra (ρ.comp g) E; x • f) =
      letI := ρ.dualModuleOverCompletedGroupAlgebra E
      completedGroupAlgebra.map R g hg x • f :=
  haveI := HasOpenNormalInvariants.comp (ρ := ρ) hg
  LinearMap.ext fun v ↦ by
    rw [dualModuleOverCompletedGroupAlgebra_smul_apply,
      dualModuleOverCompletedGroupAlgebra_smul_apply, completedGroupAlgebra.antipode_map,
      MulOpposite.unop_op, completedSMul_map]

variable {ρ} in
/-- **Duals of invariants under a finitely generated dual.** Let `S` be a submodule of the vectors
fixed by an open normal subgroup `N` of finite index, and `E` an injective `R`-module. If the dual
`Hom_R(V, E)` is finitely generated over `R[[Γ]]`, then `Hom_R(S, E)` is finitely generated over
`R`. -/
theorem finite_linearMap_of_finite_dual_over_completedGroupAlgebra [Small.{v} R]
    [Module.Injective R E] (h : letI := ρ.dualModuleOverCompletedGroupAlgebra E
      Module.Finite (completedGroupAlgebra R Γ) (V →ₗ[R] E))
    (N : OpenNormalSubgroup Γ) [Finite (Γ ⧸ N.toSubgroup)] {S : Submodule R V}
    (hS : S ≤ invariants (ρ.comp N.toSubgroup.subtype)) : Module.Finite R (S →ₗ[R] E) := by
  let := ρ.dualModuleOverCompletedGroupAlgebra E
  have := ρ.isScalarTower_dualModuleOverCompletedGroupAlgebra E
  obtain ⟨s, hs⟩ := h.fg_top
  -- The functionals `f ∘ ρ γ⁻¹` on `S`, for `f` in `s` and `γ` a representative of `Γ ⧸ N`.
  let r : (V →ₗ[R] E) →ₗ[R] S →ₗ[R] E := S.subtype.lcomp R E
  let t (i : s × Γ ⧸ N.toSubgroup) : S →ₗ[R] E :=
    r (completedGroupAlgebra.of R Γ i.2.out • i.1.val)
  -- On `S`, an element of `R[[Γ]]` acts on functionals through its projection to `R[Γ ⧸ N]`.
  have hr (x y : completedGroupAlgebra R Γ)
      (hxy : completedGroupAlgebra.proj R Γ N x = completedGroupAlgebra.proj R Γ N y)
      (f : V →ₗ[R] E) : r (x • f) = r (y • f) := LinearMap.ext fun v ↦ by
    have hv := ρ.completedSMul_eq_of_proj_eq (N := N)
      (x := (completedGroupAlgebra.antipode R Γ x).unop)
      (y := (completedGroupAlgebra.antipode R Γ y).unop)
      (by rw [completedGroupAlgebra.proj_unop_antipode, completedGroupAlgebra.proj_unop_antipode,
        hxy]) (hS v.property)
    rw [LinearMap.lcomp_apply, LinearMap.lcomp_apply,
      dualModuleOverCompletedGroupAlgebra_smul_apply,
      dualModuleOverCompletedGroupAlgebra_smul_apply, Submodule.subtype_apply, hv]
  have hmem (f : V →ₗ[R] E) (x : completedGroupAlgebra R Γ) :
      r (x • f) ∈ Submodule.span R (Set.range t) := by
    have hf : f ∈ Submodule.span (completedGroupAlgebra R Γ) (s : Set (V →ₗ[R] E)) :=
      hs ▸ Submodule.mem_top
    induction hf using Submodule.span_induction generalizing x with
    | mem f hf =>
      obtain ⟨y, hy, hyx⟩ := completedGroupAlgebra.exists_mem_span_range_of_proj_eq R Γ x N
      rw [hr x y hyx.symm]
      clear hyx
      induction hy using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨γ, rfl⟩ := hz
        refine Submodule.subset_span ⟨(⟨f, hf⟩, γ), hr _ _ ?_ f⟩
        rw [completedGroupAlgebra.proj_of, completedGroupAlgebra.proj_of, QuotientGroup.out_eq']
      | zero => simp
      | add y z _ _ hy hz => rw [add_smul, map_add]; exact add_mem hy hz
      | smul c y _ hy => rw [smul_assoc, map_smul]; exact Submodule.smul_mem _ _ hy
    | zero => simp
    | add f g _ _ hf hg => rw [smul_add, map_add]; exact add_mem (hf x) (hg x)
    | smul y f _ hf => rw [smul_smul]; exact hf _
  -- Every functional on `S` extends to `V`, so these finitely many functionals span.
  refine Module.finite_def.2 (Submodule.fg_def.2 ⟨_, Set.finite_range t, eq_top_iff.2 fun g _ ↦ ?_⟩)
  obtain ⟨f, rfl⟩ := Module.Injective.extension_property R E S V S.subtype S.subtype_injective g
  have hf := hmem f 1
  rwa [one_smul] at hf

/-! ### Functoriality -/

variable {ρ σ τ} [HasOpenNormalInvariants σ]

variable (E) in
/-- **Functoriality of the dual.** The map `Hom_R(W, E) → Hom_R(V, E)` induced by an intertwining
map `V → W` is `R[[Γ]]`-linear. -/
noncomputable def IntertwiningMap.dualMapOverCompletedGroupAlgebra (g : ρ.IntertwiningMap σ) :
    letI := σ.dualModuleOverCompletedGroupAlgebra E
    letI := ρ.dualModuleOverCompletedGroupAlgebra E
    (W →ₗ[R] E) →ₗ[completedGroupAlgebra R Γ] V →ₗ[R] E :=
  letI := σ.dualModuleOverCompletedGroupAlgebra E
  letI := ρ.dualModuleOverCompletedGroupAlgebra E
  { toFun := fun f ↦ f ∘ₗ g.toLinearMap
    map_add' := fun _ _ ↦ LinearMap.add_comp _ _ _
    map_smul' := fun x f ↦ LinearMap.ext fun v ↦ by
      simp [g.map_completedSMul] }

@[simp]
theorem IntertwiningMap.dualMapOverCompletedGroupAlgebra_apply_apply (g : ρ.IntertwiningMap σ)
    (f : W →ₗ[R] E) (v : V) : g.dualMapOverCompletedGroupAlgebra E f v = f (g v) :=
  (rfl)

/-- The identity map induces the identity on the dual. -/
@[simp]
theorem IntertwiningMap.dualMapOverCompletedGroupAlgebra_id :
    letI := ρ.dualModuleOverCompletedGroupAlgebra E
    (IntertwiningMap.id ρ).dualMapOverCompletedGroupAlgebra E = LinearMap.id :=
  letI := ρ.dualModuleOverCompletedGroupAlgebra E
  LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by simp

/-- The maps induced on duals compose contravariantly. -/
@[simp]
theorem IntertwiningMap.dualMapOverCompletedGroupAlgebra_comp [HasOpenNormalInvariants τ]
    (h : σ.IntertwiningMap τ) (g : ρ.IntertwiningMap σ) :
    letI := ρ.dualModuleOverCompletedGroupAlgebra E
    letI := σ.dualModuleOverCompletedGroupAlgebra E
    letI := τ.dualModuleOverCompletedGroupAlgebra E
    (h.comp g).dualMapOverCompletedGroupAlgebra E =
      (g.dualMapOverCompletedGroupAlgebra E).comp (h.dualMapOverCompletedGroupAlgebra E) :=
  letI := ρ.dualModuleOverCompletedGroupAlgebra E
  letI := σ.dualModuleOverCompletedGroupAlgebra E
  letI := τ.dualModuleOverCompletedGroupAlgebra E
  LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by simp

/-- A surjective intertwining map induces an injective map of duals, so the dual of a quotient of
`V` is an `R[[Γ]]`-submodule of the dual of `V`. -/
theorem IntertwiningMap.dualMapOverCompletedGroupAlgebra_injective (g : ρ.IntertwiningMap σ)
    (hg : Function.Surjective g) :
    Function.Injective (g.dualMapOverCompletedGroupAlgebra E) :=
  Function.Surjective.injective_linearMapComp_right (g := g.toLinearMap) hg

end Module

/-! ### Integration and the dual of the locally constant functions -/

section Compact

variable [ContinuousMul Γ] [CompactSpace Γ] {E}

/-- The integral of `f` against `x` is the value at `1` of the translate of `f` by the antipode of
`x`. -/
theorem _root_.TauCeti.completedGroupAlgebra.integral_apply_eq_completedSMul
    (x : completedGroupAlgebra R Γ) (f : LocallyConstant Γ E) :
    completedGroupAlgebra.integral R Γ E x f = (locallyConstantRep R Γ Γ E).completedSMul
      (completedGroupAlgebra.antipode R Γ x).unop f 1 := by
  obtain ⟨N, h, hh⟩ := f.isLocallyConstant.exists_comp_quotientMk_eq
  have hf (γ : Γ) : f γ = h γ := (congrFun hh γ).symm
  have hN : f ∈ invariants ((locallyConstantRep R Γ Γ E).comp N.toSubgroup.subtype) :=
    (mem_invariants _ _).2 fun n ↦ LocallyConstant.ext fun γ ↦ by
      have hn : ((n : Γ)⁻¹ : Γ ⧸ N.toSubgroup) = 1 :=
        (QuotientGroup.eq_one_iff _).2 (inv_mem n.property)
      simp [hf, hn]
  have := N.toSubgroup.quotient_finite_of_isOpen N.isOpen
  have := Fintype.ofFinite (Γ ⧸ N.toSubgroup)
  -- Evaluation at `1` on the functions fixed by `N`.
  let e : invariants ((locallyConstantRep R Γ Γ E).comp N.toSubgroup.subtype) →ₗ[R] E :=
    { toFun := fun g ↦ (g : LocallyConstant Γ E) 1
      map_add' := fun _ _ ↦ by simp
      map_smul' := fun _ _ ↦ by simp }
  have he (q : Γ ⧸ N.toSubgroup) :
      e (quotientToInvariants (locallyConstantRep R Γ Γ E) N.toSubgroup q ⟨f, hN⟩) = h q⁻¹ := by
    obtain ⟨γ, rfl⟩ := QuotientGroup.mk_surjective q
    simp [e, hf]
  let c := (completedGroupAlgebra.proj R Γ N x).coeff
  -- Both sides are finite sums over `Γ ⧸ N`, matched by inversion.
  have hleft : completedGroupAlgebra.integral R Γ E x f = ∑ q, c q • h q := by
    rw [completedGroupAlgebra.integral_eq_linearCombination x hf, Finsupp.linearCombination_apply,
      Finsupp.sum_fintype _ _ fun q ↦ zero_smul R (h q)]
  have hright : (locallyConstantRep R Γ Γ E).completedSMul
      (completedGroupAlgebra.antipode R Γ x).unop f 1 = ∑ q, c q⁻¹ • h q⁻¹ := by
    rw [completedSMul_eq_completedAsAlgebraHom _ _ hN, completedAsAlgebraHom_apply,
      completedGroupAlgebra.proj_unop_antipode, asAlgebraHom_eq_sum, LinearMap.sum_apply]
    refine (map_sum e _ _).trans (Finset.sum_congr rfl fun q _ ↦ ?_)
    simp [he, c, MonoidAlgebra.coeff_antipode]
  rw [hleft, hright]
  exact (Equiv.sum_comp (Equiv.inv _) fun q ↦ c q • h q).symm

/-- **Integration is linear over the completed group algebra**: for the action of `R[[Γ]]` on
`Hom_R(C^∞(Γ, E), E)` dual to translation, integrating against `x * y` is the action of `x` on
integration against `y`. -/
theorem _root_.TauCeti.completedGroupAlgebra.integral_mul (x y : completedGroupAlgebra R Γ) :
    letI := (locallyConstantRep R Γ Γ E).dualModuleOverCompletedGroupAlgebra E
    completedGroupAlgebra.integral R Γ E (x * y) =
      x • completedGroupAlgebra.integral R Γ E y :=
  LinearMap.ext fun f ↦ by
    rw [dualModuleOverCompletedGroupAlgebra_smul_apply,
      completedGroupAlgebra.integral_apply_eq_completedSMul,
      completedGroupAlgebra.integral_apply_eq_completedSMul, map_mul, MulOpposite.unop_mul,
      mul_completedSMul]

/-! ### Generators of the dual -/

variable [IsSmooth ρ]

/-- The action of `x` on a functional `f` integrates the matrix coefficients of `f` against `x`. -/
theorem dualModuleOverCompletedGroupAlgebra_smul_apply_eq_integral (x : completedGroupAlgebra R Γ)
    (f : V →ₗ[R] E) (v : V) :
    letI := ρ.dualModuleOverCompletedGroupAlgebra E
    (x • f) v = completedGroupAlgebra.integral R Γ E x (ρ.matrixCoefficientMapCompInv f v) := by
  rw [dualModuleOverCompletedGroupAlgebra_smul_apply,
    completedGroupAlgebra.integral_apply_eq_completedSMul, ← IntertwiningMap.map_completedSMul,
    matrixCoefficientMapCompInv_apply_apply, inv_one, map_one, one_apply_eq_self]

variable [IsLocalRing R] [IsNoetherianRing R] [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
  [Small.{v} R] {ι : IsLocalRing.ResidueField R →ₗ[R] E}

/-- **Generators of the dual of a smooth representation.** Let `ρ` be a smooth representation of a
compact group over a complete Noetherian local ring, and `E` an injective envelope of the residue
field. Finitely many functionals `f i : V → E` generate `Hom_R(V, E)` over `R[[Γ]]` exactly when
their translates separate the points of `V`: no nonzero vector is killed by all the functionals
`f i ∘ ρ γ`. -/
theorem span_range_eq_top_iff_translates_separatePoints (hι : IsInjectiveEnvelope ι) {I : Type*}
    [Finite I] (f : I → V →ₗ[R] E) :
    letI := ρ.dualModuleOverCompletedGroupAlgebra E
    Submodule.span (completedGroupAlgebra R Γ) (Set.range f) = ⊤ ↔
      ∀ v : V, (∀ i γ, f i (ρ γ v) = 0) → v = 0 := by
  classical
  let := ρ.dualModuleOverCompletedGroupAlgebra E
  have := hι.moduleInjective
  have := Fintype.ofFinite I
  refine ⟨fun h v hv ↦ ?_, fun h ↦ eq_top_iff.2 fun g _ ↦ ?_⟩
  · -- Every functional kills `v`, hence `v = 0`.
    by_contra hv0
    obtain ⟨g, hg⟩ := exists_apply_ne_zero_of_injective hι.injective hv0
    have hgmem : g ∈ Submodule.span (completedGroupAlgebra R Γ) (Set.range f) :=
      h ▸ Submodule.mem_top
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hgmem
    refine hg ?_
    rw [LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have h0 : ρ.matrixCoefficientMapCompInv (f i) v = 0 := LocallyConstant.ext fun γ ↦ by
      rw [matrixCoefficientMapCompInv_apply_apply, hv, zero_apply]
    rw [dualModuleOverCompletedGroupAlgebra_smul_apply_eq_integral, h0, map_zero]
  · -- The matrix coefficients embed `V` into a finite power of the locally constant functions, so
    -- `g` extends to that power, where functionals are given by elements of `R[[Γ]]`.
    let Φ : V →ₗ[R] I → LocallyConstant Γ E :=
      LinearMap.pi fun i ↦ (ρ.matrixCoefficientMapCompInv (f i)).toLinearMap
    have hΦi (v : V) (i : I) : Φ v i = ρ.matrixCoefficientMapCompInv (f i) v := by
      rw [LinearMap.pi_apply, IntertwiningMap.toLinearMap_apply]
    have hΦ : Function.Injective Φ := (injective_iff_map_eq_zero Φ).2 fun v hv ↦ h v fun i γ ↦ by
      rw [← inv_inv γ, ← matrixCoefficientMapCompInv_apply_apply, ← hΦi, hv, Pi.zero_apply,
        zero_apply]
    obtain ⟨G, hG⟩ := Module.Injective.extension_property R E V _ Φ hΦ g
    choose x hx using fun i ↦
      (completedGroupAlgebra.integral_bijective (Γ := Γ) hι).2
        (G ∘ₗ LinearMap.single R (fun _ ↦ LocallyConstant Γ E) i)
    refine (Submodule.mem_span_range_iff_exists_fun _).2 ⟨x, LinearMap.ext fun v ↦ ?_⟩
    -- `G` is assembled from its restrictions to the coordinates.
    have hsum := LinearMap.congr_fun ((LinearMap.lsum R (fun _ ↦ LocallyConstant Γ E)
      R).apply_symm_apply G) (Φ v)
    rw [LinearMap.lsum_apply, LinearMap.sum_apply] at hsum
    rw [LinearMap.sum_apply, ← hG, LinearMap.comp_apply, ← hsum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [dualModuleOverCompletedGroupAlgebra_smul_apply_eq_integral, hx]
    simp [hΦi]

end Compact

end Representation
