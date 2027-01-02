/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.PGroup
public import Mathlib.RepresentationTheory.FiniteIndex
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Coinduced.Functor
import TauCeti.GroupTheory.Coset.Basic
import TauCeti.GroupTheory.PGroup.Basic
import TauCeti.RepresentationTheory.FiniteIndex

/-!
# Coinduction along a subgroup of finite index

For a subgroup `U` of a topological group `G` and a `U`-module `A`, an element of the coinduced
module `Coind_U^G A` of `TauCeti.DiscreteCoind` is determined by its values on a right transversal
of `U`, since `f (u * g) = u • f g`. When `U` has finite index and `A` is finite this makes
`Coind_U^G A` finite. When moreover `U` is open and acts trivially on `A`, every function on the
coset space extends: `Coind_U^G A` is the module of *all* functions `G ⧸ U → A`, read through
`g ↦ g⁻¹` because the coinduced functions are constant on right cosets while `G ⧸ U` is the space
of left cosets. This is the permutation module `A[G ⧸ U]`, of order `|A| ^ [G : U]`.

## Main definitions

* `TauCeti.DiscreteCoind.quotientPiAddEquiv`: for an open `U` acting trivially on `A`, the
  additive equivalence `Coind_U^G A ≃+ (G ⧸ U → A)`; `quotientPiAddEquiv_smul_apply` records that
  it carries the action of `G` on `Coind_U^G A` to the permutation action on `G ⧸ U → A`.

## Main results

* `TauCeti.discreteCoindAddEquivAlgebraic_trace`: for a discrete group `G` and a finite-index
  subgroup `U`, the counit of `Rep.coindResAdjunction` on `Rep.ofDistribMulAction ℤ G M`,
  composed with `discreteCoindAddEquivAlgebraic`, equals `DiscreteCoind.trace`.
* `TauCeti.DiscreteCoind.instFinite`: `Coind_U^G A` is finite for finite `A` and finite-index
  `U`, since restriction to a right transversal is injective.
* `TauCeti.DiscreteCoind.isAddPGroup_of_finiteIndex`: for finite-index `U`, `Coind_U^G A` is
  `p`-primary torsion if `A` is, with no compactness assumption on `G`.
* `TauCeti.DiscreteCoind.sum_single`: for an open finite-index `U`, a coinduced function is the
  sum of its singles `TauCeti.DiscreteCoind.single` over a right transversal, so `Coind_U^G A` is
  the direct sum of `[G : U]` copies of `A`. Consequently additive homomorphisms out of
  `Coind_U^G A` are determined by the singles (`TauCeti.DiscreteCoind.addMonoidHom_ext_single`).
* `TauCeti.DiscreteCoind.homEquiv`: for an open finite-index `U`, Frobenius reciprocity
  `Hom_U(A, N) ≃ Hom_G(Coind_U^G A, N)`, given by
  `TauCeti.DiscreteCoind.traceComp φ : f ↦ ∑ x, x • φ (f x⁻¹)`.
* `TauCeti.DiscreteCoind.natCard_of_isOpen`: `|Coind_U^G A| = |A| ^ [G : U]` for an open
  finite-index `U` acting trivially on `A`.
* `TauCeti.DiscreteCoind.trace_eq_inv_smul_apply`: the trace of a coinduced function supported
  on the single right coset `U * g` is `g⁻¹ • f g`.
* `TauCeti.DiscreteCoind.trace_map_single`: the trace of the coinduction of an equivariant map
  `f : A → M` applied to `single hU g a` is `g⁻¹ • f a`.
* `TauCeti.DiscreteCoind.trace_single` and `TauCeti.DiscreteCoind.trace_surjective`: for an open
  finite-index `U` and a discrete `G`-module `M`, the trace of `single g m` is `g⁻¹ • m`, so the
  trace `Coind_U^G M → M` is surjective.
* `TauCeti.DiscreteCoind.trace_eq_relIndex_nsmul_of_forall_smul_eq`,
  `TauCeti.DiscreteCoind.trace_eq_zero_of_forall_smul_eq`: on the `G`-invariants of `Coind_V^G M`,
  for `V ≤ U` with `U` fixing the constant value of a `G`-invariant function, its trace is
  `[U : V]` times the norm along `G ⧸ U`; in particular it vanishes when `[U : V]` kills `M`.
  This is the co-effaceability of `H⁰` that
  Tate's duality argument for the cohomological dimension of a Demushkin group uses (Serre,
  *Structure de certains pro-p-groupes*, §9.1).
-/

public section

namespace TauCeti

universe u v

namespace DiscreteCoind

section Transversal

variable {G : Type u} [Group G] [TopologicalSpace G] {U : Subgroup G}
  {A : Type v} [AddCommGroup A] [DistribMulAction U A]

/-- **Restriction to a right transversal is injective.** An element of `Coind_U^G A` is determined
by its values at the representatives `(Quotient.out x)⁻¹`, `x : G ⧸ U`, which form a right
transversal of `U` in `G`. -/
private theorem apply_out_inv_injective :
    Function.Injective fun (f : DiscreteCoind G U A) (x : G ⧸ U) => f (Quotient.out x)⁻¹ := by
  intro f f' h
  ext g
  obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul U g⁻¹
  have hg : g = (u : G) * ((QuotientGroup.mk g⁻¹ : G ⧸ U).out)⁻¹ := by
    rw [hu, mul_inv_rev, inv_inv, mul_inv_cancel_left]
  have h' := congrFun h (QuotientGroup.mk g⁻¹)
  simp only at h'
  rw [hg, apply_mul, apply_mul, h']

/-- `Coind_U^G A` is finite when `A` is finite and `U` has finite index. -/
instance instFinite [Finite A] [U.FiniteIndex] : Finite (DiscreteCoind G U A) :=
  Finite.of_injective _ apply_out_inv_injective

variable (G U) in
/-- `Coind_U^G A` is `p`-primary torsion when `A` is and `U` has finite index. Over a compact group
no finiteness of the index is needed (`TauCeti.isAddPGroup_discreteCoind`). -/
theorem isAddPGroup_of_finiteIndex [U.FiniteIndex] {p : ℕ} (hA : IsAddPGroup p A) :
    IsAddPGroup p (DiscreteCoind G U A) :=
  (IsAddPGroup.pi fun _ : G ⧸ U ↦ hA).of_injective
    (AddMonoidHom.mk' (fun f x ↦ f (Quotient.out x)⁻¹) fun _ _ ↦ rfl) apply_out_inv_injective

omit [TopologicalSpace G] in
/-- A coset `x : G ⧸ U` is the class of `h⁻¹` exactly when `h * x.out ∈ U`: the right coset
`U * x.out⁻¹` of the transversal element `x.out⁻¹` contains `h` exactly when `x = h⁻¹ U`. -/
private theorem mk_inv_eq_iff (h : G) (x : G ⧸ U) :
    (QuotientGroup.mk h⁻¹ : G ⧸ U) = x ↔ h * x.out ∈ U := by
  conv_lhs => rw [← QuotientGroup.out_eq' x]
  rw [QuotientGroup.eq, inv_inv]

end Transversal

section Single

variable {G : Type u} [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G] {U : Subgroup G}
  [U.FiniteIndex] {A : Type v} [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
  [DistribMulAction U A] [ContinuousSMul U A] (hU : IsOpen (U : Set G))

attribute [local instance] Subgroup.fintypeQuotientOfFiniteIndex

/-- **A coinduced function is the sum of its singles over a right transversal.** For an open
subgroup `U` of finite index, `f = ∑_{x : G ⧸ U} single x.out⁻¹ (f x.out⁻¹)`: the right cosets
`U * x.out⁻¹` partition `G`, and on each of them `f` agrees with the single of its value at the
representative. -/
theorem sum_single (f : DiscreteCoind G U A) :
    ∑ x : G ⧸ U, single G U A hU x.out⁻¹ (f x.out⁻¹) = f := by
  ext h
  rw [sum_apply, Finset.sum_eq_single (QuotientGroup.mk h⁻¹)]
  · set x : G ⧸ U := QuotientGroup.mk h⁻¹
    have hx : h * x.out ∈ U := (mk_inv_eq_iff h x).1 rfl
    have hh : h = ((⟨h * x.out, hx⟩ : U) : G) * x.out⁻¹ := by simp
    rw [hh, single_apply_mul, ← apply_mul]
  · intro x _ hx
    refine single_apply_of_notMem hU _ fun hmem => hx ?_
    rw [inv_inv] at hmem
    exact ((mk_inv_eq_iff h x).2 hmem).symm
  · exact fun h => (h (Finset.mem_univ _)).elim

include hU in
/-- **Additive homomorphisms out of `Coind_U^G A` are determined by the singles**, for an open
subgroup `U` of finite index. -/
theorem addMonoidHom_ext_single {B : Type*} [AddCommMonoid B] {φ ψ : DiscreteCoind G U A →+ B}
    (h : ∀ (g : G) (a : A), φ (single G U A hU g a) = ψ (single G U A hU g a)) : φ = ψ :=
  AddMonoidHom.ext fun f => by
    rw [← sum_single hU f, _root_.map_sum, _root_.map_sum]
    exact Finset.sum_congr rfl fun _ _ => h _ _

end Single

section Trivial

variable {G : Type u} [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G] {U : Subgroup G}
  {A : Type v} [AddCommGroup A] [DistribMulAction U A]

variable (G U A) in
/-- **The coinduced module of a trivial module along an open subgroup is the permutation
module.** For an open subgroup `U` acting trivially on `A`, the coinduced module `Coind_U^G A` is
the module of all functions `G ⧸ U → A`: a coinduced function is constant on the right cosets of
`U`, and `g ↦ g⁻¹` matches right cosets with the left cosets that make up `G ⧸ U`. -/
def quotientPiAddEquiv (hU : IsOpen (U : Set G)) (htriv : ∀ (u : U) (a : A), u • a = a) :
    DiscreteCoind G U A ≃+ (G ⧸ U → A) where
  toFun f := Quotient.lift (fun g : G => f g⁻¹) fun a b hab => by
    have hab' : a⁻¹ * b ∈ U := QuotientGroup.leftRel_apply.1 hab
    have hb : b⁻¹ = ((⟨(a⁻¹ * b)⁻¹, U.inv_mem hab'⟩ : U) : G) * a⁻¹ := by
      rw [Subgroup.coe_mk, mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel, mul_one]
    rw [hb, apply_mul, htriv]
  invFun φ := mk G U A (fun g => φ (QuotientGroup.mk g⁻¹))
    (by
      have hlc : IsLocallyConstant fun g : G => (QuotientGroup.mk g⁻¹ : G ⧸ U) := by
        rw [IsLocallyConstant.iff_eventually_eq]
        intro g
        -- The inverse-coset map is constant on the open right coset `U * g`.
        have hg : ∀ᶠ x in nhds g, x * g⁻¹ ∈ U :=
          (hU.preimage (continuous_mul_const g⁻¹)).mem_nhds (by simp)
        filter_upwards [hg] with x hx
        exact QuotientGroup.eq.mpr (by simpa only [inv_inv] using hx)
      exact hlc.comp φ)
    (fun u g => by rw [mul_inv_rev, QuotientGroup.mk_mul_of_mem _ (U.inv_mem u.property), htriv])
  left_inv f := ext fun g => by
    rw [mk_apply]
    exact congrArg f (inv_inv g)
  right_inv φ := funext fun x => by
    induction x using QuotientGroup.induction_on with
    | H g => exact congrArg φ (congrArg _ (inv_inv g))
  map_add' f f' := funext fun x => by
    induction x using QuotientGroup.induction_on with
    | H g => exact congrFun (coe_add f f') g⁻¹

variable (hU : IsOpen (U : Set G)) (htriv : ∀ (u : U) (a : A), u • a = a)

/-- `quotientPiAddEquiv` reads a coinduced function at the inverse of a coset representative. -/
@[simp]
theorem quotientPiAddEquiv_apply_mk (f : DiscreteCoind G U A) (g : G) :
    quotientPiAddEquiv G U A hU htriv f (QuotientGroup.mk g) = f g⁻¹ := (rfl)

/-- The inverse of `quotientPiAddEquiv` sends `φ : G ⧸ U → A` to the coinduced function
`g ↦ φ (g⁻¹ U)`. -/
@[simp]
theorem quotientPiAddEquiv_symm_apply (φ : G ⧸ U → A) (g : G) :
    (quotientPiAddEquiv G U A hU htriv).symm φ g = φ (QuotientGroup.mk g⁻¹) := (rfl)

/-- **`quotientPiAddEquiv` is `G`-equivariant.** The action `(g • f) x = f (x * g)` of `G` on
`Coind_U^G A` corresponds to the permutation action `(g • φ) y = φ (g⁻¹ • y)` on `G ⧸ U → A`, for
the translation action of `G` on the coset space `G ⧸ U`. -/
@[simp]
theorem quotientPiAddEquiv_smul_apply (g : G) (f : DiscreteCoind G U A) (y : G ⧸ U) :
    quotientPiAddEquiv G U A hU htriv (g • f) y =
      quotientPiAddEquiv G U A hU htriv f (g⁻¹ • y) := by
  induction y using QuotientGroup.induction_on with
  | H x =>
    rw [MulAction.Quotient.smul_mk, smul_eq_mul, quotientPiAddEquiv_apply_mk,
      quotientPiAddEquiv_apply_mk, coe_smul, mul_inv_rev, inv_inv]

include hU htriv in
/-- **The order of the coinduced module of a trivial module.** For an open subgroup `U` of finite
index acting trivially on `A`, `Coind_U^G A` has `|A| ^ [G : U]` elements. -/
theorem natCard_of_isOpen [U.FiniteIndex] :
    Nat.card (DiscreteCoind G U A) = Nat.card A ^ U.index := by
  rw [Nat.card_congr (quotientPiAddEquiv G U A hU htriv).toEquiv, Nat.card_fun, U.index_eq_card]

end Trivial

section Trace

variable {G : Type u} [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G] {U : Subgroup G}
  [U.FiniteIndex] {M : Type v} [AddCommGroup M] [DistribMulAction G M]

attribute [local instance] Subgroup.fintypeQuotientOfFiniteIndex

/-- **The trace of a function supported on one right coset**: if `f` vanishes off `U * g`, then
`tr f = g⁻¹ • f g`. In the trace `∑_{x : G ⧸ U} x.out • f x.out⁻¹` only the coset `x = g⁻¹ U`
contributes, and there `x.out⁻¹ = u * g` with `u = x.out⁻¹ * g⁻¹`, so the term is
`x.out • u • f g = g⁻¹ • f g`. -/
theorem trace_eq_inv_smul_apply (f : DiscreteCoind G U M) (g : G)
    (hf : ∀ x, x * g⁻¹ ∉ U → f x = 0) : trace G U M f = g⁻¹ • f g := by
  rw [trace_apply, Finset.sum_eq_single (QuotientGroup.mk g⁻¹)]
  · set x : G ⧸ U := QuotientGroup.mk g⁻¹
    have hx : g * x.out ∈ U := (mk_inv_eq_iff g x).1 rfl
    have hout : x.out⁻¹ = ((⟨(g * x.out)⁻¹, U.inv_mem hx⟩ : U) : G) * g := by
      simp [mul_inv_rev]
    rw [hout, apply_mul, Subgroup.smul_def, ← mul_smul]
    congr 1
    simp [mul_inv_rev]
  · intro x _ hx
    have hmem : x.out⁻¹ * g⁻¹ ∉ U := fun hmem =>
      hx ((mk_inv_eq_iff g x).2 (by simpa [mul_inv_rev] using U.inv_mem hmem)).symm
    rw [hf _ hmem, smul_zero]
  · exact fun h => (h (Finset.mem_univ _)).elim

/-- **The trace of a coinduced single**: for a `U`-equivariant linear map `f : A → M` into a
`G`-module, the trace of the coinduction of `f` applied to `single hU g a` is `g⁻¹ • f a`. Only the
coset of `g⁻¹` contributes to the trace. -/
theorem trace_map_single {R A : Type*} [Semiring R] [AddCommGroup A] [Module R A]
    [TopologicalSpace A] [DiscreteTopology A] [DistribMulAction U A] [ContinuousSMul U A]
    [SMulCommClass U R A] [Module R M] [SMulCommClass U R M] (hU : IsOpen (U : Set G))
    (f : A →ₗ[R] M) (hf : ∀ (u : U) (a : A), f (u • a) = u • f a) (g : G) (a : A) :
    trace G U M (map f hf (single G U A hU g a)) = g⁻¹ • f a := by
  rw [trace_eq_inv_smul_apply _ g fun x hx => by
      rw [map_apply, single_apply_of_notMem hU a hx, _root_.map_zero],
    map_apply, single_apply_self]

variable [TopologicalSpace M] [DiscreteTopology M] [ContinuousSMul U M]

/-- **The trace of a single**: `tr (single g m) = g⁻¹ • m`, since `single g m` is supported on
the right coset `U * g` with value `m` at `g`. Not a `simp` lemma, because
`TauCeti.DiscreteCoind.trace_apply` already takes its left-hand side apart. -/
theorem trace_single (hU : IsOpen (U : Set G)) (g : G) (m : M) :
    trace G U M (single G U M hU g m) = g⁻¹ • m := by
  rw [trace_eq_inv_smul_apply _ g fun _ hx => single_apply_of_notMem hU m hx, single_apply_self]

/-- **The trace `Coind_U^G M → M` of an open subgroup is surjective**: `m` is the trace of
`single 1 m`, the function that is `g ↦ g • m` on `U` and `0` off `U`. -/
theorem trace_surjective (hU : IsOpen (U : Set G)) : Function.Surjective (trace G U M) :=
  fun m => ⟨single G U M hU 1 m, by rw [trace_single, inv_one, one_smul]⟩

end Trace

section HomEquiv

variable {G : Type u} [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G] {U : Subgroup G}
  [U.FiniteIndex] {A : Type v} [AddCommGroup A] [DistribMulAction U A]
  {N : Type*} [AddCommGroup N] [DistribMulAction G N]

attribute [local instance] Subgroup.fintypeQuotientOfFiniteIndex

/-- The `G`-equivariant homomorphism `f ↦ ∑ x, x • φ (f x⁻¹)`, `x : G ⧸ U`, out of `Coind_U^G A`
attached to a `U`-equivariant homomorphism `φ` from `A` to a `G`-module. -/
noncomputable def traceComp (φ : A →+[U] N) : DiscreteCoind G U A →+[G] N :=
  (trace G U N).comp (mapHom (φ : A →+ N) (_root_.map_smul φ))

theorem traceComp_apply (φ : A →+[U] N) (f : DiscreteCoind G U A) :
    traceComp φ f = ∑ x : G ⧸ U, x.out • φ (f x.out⁻¹) := by
  simp only [traceComp, DistribMulActionHom.comp_apply, trace_apply, mapHom_apply,
    DistribMulActionHom.coe_fn_coe]

/-- On the unit `M → Coind_U^G M` of a `G`-module, `traceComp φ` is the norm of `φ`. -/
@[simp]
theorem traceComp_unit {M : Type*} [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction G M] [ContinuousSMul G M] (φ : M →+[U] N) (m : M) :
    traceComp φ (unit G U M m) = ∑ x : G ⧸ U, x.out • φ (x.out⁻¹ • m) := by
  simp only [traceComp_apply, unit_apply]

/-- `traceComp` is natural in the target. -/
theorem comp_traceComp {N' : Type*} [AddCommGroup N'] [DistribMulAction G N'] (f : N →+[G] N')
    {φ : A →+[U] N} {φ' : A →+[U] N'} (h : ∀ a, φ' a = f (φ a)) :
    f.comp (traceComp φ) = traceComp φ' :=
  DistribMulActionHom.ext fun a => by
    simp only [DistribMulActionHom.comp_apply, traceComp_apply, _root_.map_sum, _root_.map_smul, h]

variable [TopologicalSpace A] [DiscreteTopology A] [ContinuousSMul U A] (hU : IsOpen (U : Set G))

@[simp]
theorem traceComp_single (φ : A →+[U] N) (g : G) (a : A) :
    traceComp φ (single G U A hU g a) = g⁻¹ • φ a := by
  rw [traceComp, DistribMulActionHom.comp_apply, mapHom_eq_map]
  exact trace_map_single hU (φ : A →+ N).toIntLinearMap (_root_.map_smul φ) g a

/-- **Frobenius reciprocity out of `Coind_U^G A`** for an open subgroup `U` of finite index, where
coinduction is also induction: the `G`-equivariant homomorphisms `Coind_U^G A → N` are the
`U`-equivariant homomorphisms `A → N`. The equivalence is `TauCeti.DiscreteCoind.traceComp`, and its
inverse is composition with `a ↦ single 1 a`. -/
noncomputable def homEquiv : (A →+[U] N) ≃ (DiscreteCoind G U A →+[G] N) where
  toFun := traceComp
  invFun ψ :=
    { (ψ : DiscreteCoind G U A →+ N).comp (single G U A hU 1) with
      map_smul' := fun u a => by
        have h : single G U A hU 1 (u • a) = (u : G) • single G U A hU 1 a := by
          rw [smul_single, one_mul, ← mul_one (u : G)⁻¹, ← Subgroup.coe_inv, single_mul, inv_inv]
        exact (congrArg ψ h).trans (_root_.map_smul ψ (u : G) _) }
  left_inv φ := DistribMulActionHom.ext fun a =>
    (traceComp_single hU φ 1 a).trans (by rw [inv_one, one_smul])
  right_inv ψ := DistribMulActionHom.ext fun f => by
    refine DFunLike.congr_fun (addMonoidHom_ext_single hU
      (φ := ((traceComp _ : DiscreteCoind G U A →+[G] N) : DiscreteCoind G U A →+ N))
      (ψ := (ψ : DiscreteCoind G U A →+ N)) fun g a => ?_) f
    refine (traceComp_single hU _ g a).trans <| (_root_.map_smul ψ g⁻¹ _).symm.trans <|
      congrArg ψ ?_
    rw [smul_single, one_mul, inv_inv]

@[simp]
theorem homEquiv_apply (φ : A →+[U] N) : homEquiv hU φ = traceComp φ := (rfl)

@[simp]
theorem homEquiv_symm_apply (ψ : DiscreteCoind G U A →+[G] N) (a : A) :
    (homEquiv hU).symm ψ a = ψ (single G U A hU 1 a) := (rfl)

end HomEquiv

section TraceInvariants

variable {G : Type u} [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G] {V U : Subgroup G}
  [V.FiniteIndex] [U.FiniteIndex] {M : Type v} [AddCommGroup M] [DistribMulAction G M]

attribute [local instance] Subgroup.fintypeQuotientOfFiniteIndex

/-- **The trace on invariants is a multiple of the norm.** For finite-index subgroups `V ≤ U` and
a `G`-invariant element `f` of `Coind_V^G M` whose constant value `f 1` is fixed by `U`, the trace
is `[U : V]` times the norm `∑_{q ∈ G ⧸ U} q.out • f 1`. -/
theorem trace_eq_relIndex_nsmul_of_forall_smul_eq (hVU : V ≤ U) {f : DiscreteCoind G V M}
    (hfix : ∀ u ∈ U, u • f 1 = f 1) (hf : ∀ g : G, g • f = f) :
    trace G V M f = V.relIndex U • ∑ q : G ⧸ U, q.out • f 1 := by
  rw [trace_apply]
  simp only [apply_eq_apply_one_of_forall_smul_eq hf]
  exact Subgroup.sum_out_smul_eq_relIndex_nsmul hVU hfix

omit [U.FiniteIndex] in
/-- **The trace of an invariant vanishes once the relative index kills the module.** For
finite-index subgroups `V ≤ U`, a `G`-invariant element `f` of `Coind_V^G M` whose constant value
`f 1` is fixed by `U` has zero trace if `[U : V] • m = 0` for every `m : M`. -/
theorem trace_eq_zero_of_forall_smul_eq (hVU : V ≤ U) {f : DiscreteCoind G V M}
    (hfix : ∀ u ∈ U, u • f 1 = f 1) (hkill : ∀ m : M, V.relIndex U • m = 0)
    (hf : ∀ g : G, g • f = f) :
    trace G V M f = 0 := by
  have : U.FiniteIndex := Subgroup.finiteIndex_of_le hVU
  rw [trace_eq_relIndex_nsmul_of_forall_smul_eq hVU hfix hf, hkill]

end TraceInvariants

end DiscreteCoind

section DiscreteAlgebraicComparison

variable (G : Type u) (M : Type (max u v)) [Group G] [TopologicalSpace G] [DiscreteTopology G]
  [AddCommGroup M] (U : Subgroup G) [U.FiniteIndex] [DistribMulAction G M]

open Classical in
/-- For a discrete group `G` and a finite-index subgroup `U`, the counit of
`Rep.coindResAdjunction` on `Rep.ofDistribMulAction ℤ G M`, composed with
`discreteCoindAddEquivAlgebraic`, equals `DiscreteCoind.trace`. The coefficient universe contains
the group universe, as required by the coinduction–restriction adjunction. -/
theorem discreteCoindAddEquivAlgebraic_trace (f : DiscreteCoind G U M) :
    ((Rep.coindResAdjunction ℤ U).counit.app (Rep.ofDistribMulAction ℤ G M)).hom
        (discreteCoindAddEquivAlgebraic G M U f) = DiscreteCoind.trace G U M f := by
  let e := QuotientGroup.quotientRightRelEquivQuotientLeftRel U
  let t : G ⧸ U → G := fun q ↦ ((e.symm q).out)⁻¹
  have ht (q : G ⧸ U) : (QuotientGroup.mk (t q) : G ⧸ U) = q :=
    (congrArg e (Quotient.out_eq (e.symm q))).trans (e.apply_symm_apply q)
  refine (Subgroup.coindResAdjunction_counit_app_hom_apply U
    (Rep.ofDistribMulAction ℤ G M) (discreteCoindAddEquivAlgebraic G M U f)).trans ?_
  rw [DiscreteCoind.trace_eq_sum_transversal t ht]
  let : Fintype (G ⧸ U) := Subgroup.fintypeQuotientOfFiniteIndex
  exact Fintype.sum_equiv e _ _ fun q ↦ by
    simp only [t, e.symm_apply_apply, inv_inv]
    exact (congrArg (fun m : M ↦ (Rep.ofDistribMulAction ℤ G M).ρ q.out⁻¹ m)
      (discreteCoindAddEquivAlgebraic_apply G M U f q.out)).trans
        (Rep.ofDistribMulAction_ρ_apply_apply ℤ G M q.out⁻¹ (f q.out))

end DiscreteAlgebraicComparison

end TauCeti
