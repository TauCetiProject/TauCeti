/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.OpenSubgroup
public import Mathlib.Analysis.Complex.Basic
public import TauCeti.Algebra.Group.Subgroup.Ker
public import TauCeti.Algebra.GroupAction.TypeTags
public import TauCeti.Topology.Algebra.Group.Units
public import TauCeti.GroupTheory.GroupAction.FixedPoints
import Mathlib.RingTheory.RootsOfUnity.Basic
import TauCeti.GroupTheory.OrderOfElement.Basic
import TauCeti.Topology.Compactness.Compact

/-!
# Continuity of homomorphisms and maps involving subgroups and quotients

Mathlib's `Subgroup.subtype` is a bare `MonoidHom`, and its coercion
`ContinuousMonoidHom.ofClass` applies only to bundled types that already carry a
`ContinuousMapClass` instance, so the inclusion is not available as a `ContinuousMonoidHom`. This
file packages it, and inclusions between subgroups, for the subspace topology. It also
provides inverse conjugation `n ↦ g⁻¹ * n * g` on a normal subgroup, together with its evaluation,
identity, and composition laws, and the continuous lift through a quotient by a normal subgroup.
Mathlib's `QuotientTopGroup.mk` is the quotient projection; this file adds its evaluation
(`QuotientTopGroup.mk_apply`) and its kernel (`QuotientTopGroup.ker_mk`), with their additive forms
`QuotientTopAddGroup.mk_apply` and `QuotientTopAddGroup.ker_mk`, and
`Subgroup.quotientContinuousMonoidHomEquiv` identifies continuous homomorphisms out of the
quotient with those whose kernels contain the normal subgroup.
Named compatibility proofs describe subgroup inclusions and composition of scalar/coefficient maps
for pullbacks of cochains; composition uses Mathlib's semiconjugacy API. A continuous homomorphism
compatible with actions on a monoid `M` is likewise compatible with the identity of `Additive M`
(`ContinuousMonoidHom.id_additive_smul_of_smul_eq`).
`Subgroup.fixedPoints_subtype_quotientMk_smul` records compatibility of the quotient map with the
inclusion of additive fixed points, without a continuity assumption on the action.
Values of a continuous homomorphism from a compact monoid to a discrete left-cancellative monoid
have finite order, so such a homomorphism into a torsion-free target is trivial.
A homomorphism, multiplicative or additive, from a group with continuous left translations and open
kernel is continuous for every topology on the target; for a multiplicative homomorphism into a
discrete target, continuity is equivalent to openness of the kernel. In particular a continuous
homomorphism into a discrete monoid is trivial on an open subgroup
(`ContinuousMonoidHom.exists_openSubgroup_map_eq_one`). The projections of a product of
topological monoids onto its factors are packaged as `ContinuousMonoidHom.proj`, next to Mathlib's
`ContinuousMonoidHom.fst` and `ContinuousMonoidHom.snd`. Continuous homomorphisms into a commutative
topological monoid carry the `IsOneApply` and `IsMulApply` instances, so Mathlib's generic `FunLike`
evaluation API (`FunLike.evalMonoidHom`, `prod_apply`) computes them pointwise. Inverses and integer
powers of continuous homomorphisms into a commutative topological group are computed pointwise too,
and the multiplicative isomorphism underlying a continuous multiplicative isomorphism has the same
underlying function. Precomposing the trivial continuous homomorphism with any continuous
homomorphism gives the trivial homomorphism (`ContinuousMonoidHom.one_comp`). A topologically
embedded continuous group homomorphism is also packaged as a
continuous multiplicative equivalence with its range, with forward and inverse computation rules.
The file also records the agreement of finite order before and after forgetting continuity, and the
open kernel of a finite-order continuous character into the units of a `T1` commutative integral
domain.
Kernels of continuous homomorphisms into a `T1` monoid are closed, so on a compact group the
common kernel of a family of them is approximated from outside by the common kernels of its
finite subfamilies, and the range of a continuous homomorphism out of a compact group into a
Hausdorff group is a closed subgroup.
-/

public section

namespace TauCeti

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- **Values of a continuous homomorphism from a compact monoid to a discrete left-cancellative
monoid have finite order.** The powers of `f a` lie in the image of the compact monoid, which is
finite. -/
@[to_additive /-- **Values of a continuous additive homomorphism from a compact additive monoid to
a discrete left-cancellative additive monoid have finite additive order.** The multiples of `f a`
lie in the image of the compact additive monoid, which is finite. -/]
theorem _root_.ContinuousMonoidHom.isOfFinOrder_apply_of_compactSpace
    {A B : Type*} [Monoid A] [TopologicalSpace A] [CompactSpace A]
    [LeftCancelMonoid B] [TopologicalSpace B] [DiscreteTopology B]
    (f : A →ₜ* B) (a : A) : IsOfFinOrder (f a) := by
  have hfin : (Set.range fun k : ℕ ↦ f a ^ k).Finite :=
    (isCompact_range f.continuous).finite_of_discrete.subset <| by
      rintro _ ⟨k, rfl⟩
      exact ⟨a ^ k, map_pow f a k⟩
  by_contra h
  exact Set.infinite_range_of_injective (injective_pow_iff_not_isOfFinOrder.2 h) hfin

/-- A continuous homomorphism from a compact monoid to a discrete torsion-free left-cancellative
monoid is trivial:
its image is finite, hence consists of finite-order elements. -/
@[to_additive /-- A continuous additive homomorphism from a compact additive monoid to a discrete
torsion-free left-cancellative additive monoid is zero: its image is finite. -/]
theorem _root_.ContinuousMonoidHom.eq_one_of_isMulTorsionFree
    {A B : Type*} [Monoid A] [TopologicalSpace A] [CompactSpace A]
    [LeftCancelMonoid B] [TopologicalSpace B] [DiscreteTopology B] [IsMulTorsionFree B]
    (f : A →ₜ* B) : f = 1 := by
  ext a
  by_contra ha
  exact not_isOfFinOrder_of_isMulTorsionFree ha (f.isOfFinOrder_apply_of_compactSpace a)

/-- Forgetting continuity preserves and reflects finite order when continuous homomorphisms
carry their pointwise monoid structure. -/
@[simp]
theorem _root_.ContinuousMonoidHom.isOfFinOrder_coe
    {A B : Type*} [Monoid A] [TopologicalSpace A] [CommMonoid B] [TopologicalSpace B]
    [ContinuousMul B] (f : A →ₜ* B) : IsOfFinOrder (f : A →* B) ↔ IsOfFinOrder f := by
  rw [(f : A →* B).isOfFinOrder_iff_exists_pow_apply_eq_one]
  simp only [isOfFinOrder_iff_pow_eq_one, DFunLike.ext_iff, pow_apply,
    FunLike.coe_one, Pi.one_apply, MonoidHom.coe_ofClass]

/-- A continuous character whose underlying homomorphism has finite order has open kernel when
the target consists of units of a `T₁` commutative integral domain. -/
theorem _root_.ContinuousMonoidHom.isOpen_ker_of_isOfFinOrder
    {M K : Type*} [Monoid M] [TopologicalSpace M] [CommRing K] [IsDomain K]
    [TopologicalSpace K] [T1Space K] {χ : M →ₜ* Kˣ}
    (hχ : IsOfFinOrder (χ : M →* Kˣ)) : IsOpen ((χ : M → Kˣ) ⁻¹' {1}) := by
  obtain ⟨n, hn, hχn⟩ := (χ : M →* Kˣ).isOfFinOrder_iff_exists_pow_apply_eq_one.mp hχ
  simp only [MonoidHom.coe_ofClass] at hχn
  let _ : NeZero n := ⟨hn.ne'⟩
  have hmem : ∀ x, χ x ∈ rootsOfUnity n K := fun x ↦ (mem_rootsOfUnity _ _).mpr (hχn x)
  have hset : ((χ : M → Kˣ) ⁻¹' {1}) =
      (fun x : M => (⟨χ x, hmem x⟩ : rootsOfUnity n K)) ⁻¹' {1} := by
    ext x
    simp
  rw [hset]
  exact (isOpen_discrete _).preimage (χ.continuous.subtype_mk hmem)

/-- A homomorphism with open kernel out of a group with continuous left translations is continuous
for every topology on the target: it is constant on the open coset `x * ker f` of each point `x`. -/
@[to_additive /-- An additive homomorphism with open kernel out of an additive group with continuous
left translations is continuous for every topology on the target: it is constant on the open coset
`x + ker f` of each point `x`. -/]
theorem _root_.MonoidHom.continuous_of_isOpen_ker [ContinuousConstSMul G G] {F : Type*}
    [MulOneClass F] [TopologicalSpace F] (f : G →* F) (hf : IsOpen (f.ker : Set G)) :
    Continuous f := by
  refine continuous_iff_continuousAt.mpr fun x ↦ tendsto_const_nhds.congr' ?_
  have hcoset : ∀ᶠ y in nhds x, x⁻¹ * y ∈ f.ker := by
    have hmul : Filter.Tendsto (fun y ↦ x⁻¹ * y) (nhds x) (nhds 1) := by
      simpa only [smul_eq_mul, inv_mul_cancel] using (continuous_const_smul x⁻¹).tendsto x
    exact hmul.eventually (Filter.eventually_mem_set.mpr (hf.mem_nhds (one_mem f.ker)))
  filter_upwards [hcoset] with y hy
  calc f x = f x * f (x⁻¹ * y) := by rw [MonoidHom.mem_ker.mp hy, mul_one]
    _ = f y := by rw [← map_mul, mul_inv_cancel_left]

/-- A homomorphism from a group with continuous left translations into a monoid carrying the
discrete topology is continuous exactly when its kernel is open. -/
theorem _root_.MonoidHom.continuous_iff_isOpen_ker [ContinuousConstSMul G G] {F : Type*}
    [MulOneClass F] [TopologicalSpace F] [DiscreteTopology F] (f : G →* F) :
    Continuous f ↔ IsOpen (f.ker : Set G) := by
  refine ⟨fun hf ↦ ?_, f.continuous_of_isOpen_ker⟩
  rw [MonoidHom.coe_ker]
  exact (isOpen_discrete _).preimage hf

/-- The kernel of a continuous homomorphism into a `T1` monoid is closed: it is the preimage of
the closed point `1`. -/
theorem _root_.ContinuousMonoidHom.isClosed_ker {H : Type*} [Monoid H] [TopologicalSpace H]
    [T1Space H] (φ : G →ₜ* H) : IsClosed (φ.ker : Set G) := by
  rw [MonoidHom.coe_ker]
  exact isClosed_singleton.preimage φ.continuous

/-- **A finite subfamily of kernels suffices.** In a compact group, an open set containing the
common kernel of a family of continuous homomorphisms into a `T1` monoid already contains the
common kernel of a finite subfamily: each kernel is closed, so this is the finite intersection
property. -/
theorem exists_finset_iInter_ker_subset [CompactSpace G] {H : Type*}
    [Monoid H] [TopologicalSpace H] [T1Space H] {ι : Type*} (φ : ι → G →ₜ* H)
    {U : Set G} (hU : IsOpen U) (h : ⋂ j, ((φ j).ker : Set G) ⊆ U) :
    ∃ F : Finset ι, ⋂ j ∈ F, ((φ j).ker : Set G) ⊆ U := by
  simpa only [Set.univ_inter] using isCompact_univ.exists_finset_inter_iInter_subset hU
    (fun j ↦ ((φ j).ker : Set G)) (fun j ↦ (φ j).isClosed_ker)
    (by simpa only [Set.univ_inter] using h)

/-- The range of a continuous homomorphism out of a compact group into a Hausdorff group is a
closed subgroup. -/
theorem _root_.MonoidHom.isClosed_range_of_continuous [CompactSpace G] {H : Type*} [Group H]
    [TopologicalSpace H] [T2Space H] {f : G →* H} (hf : Continuous f) :
    IsClosed (f.range : Set H) := by
  rw [MonoidHom.coe_range]
  exact (isCompact_range hf).isClosed

namespace ContinuousMonoidHom

/-- Compatible coefficient maps compose along continuous scalar homomorphisms. This supplies the
compatibility hypothesis of the composite pair `(φ.comp ψ, q.comp f)` in cochain pullbacks. -/
theorem _root_.ContinuousMonoidHom.comp_map_smul
    {A B C M N P : Type*} [Monoid A] [Monoid B] [Monoid C]
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
    [AddZero M] [AddZero N] [AddZero P]
    [SMul A M] [SMul B N] [SMul C P]
    (φ : B →ₜ* A) (ψ : C →ₜ* B) (f : M →+ N) (q : N →+ P)
    (hf : ∀ b m, f (φ b • m) = b • f m)
    (hq : ∀ c n, q (ψ c • n) = c • q n) (c : C) (m : M) :
    (q.comp f) ((φ.comp ψ) c • m) = c • (q.comp f) m := by
  simpa only [AddMonoidHom.comp_apply, ContinuousMonoidHom.coe_comp, Function.comp_apply]
    using Function.Semiconj.trans (hf (ψ c)) (hq c) m

/-- Evaluating a continuous homomorphism assembled from a homomorphism and a continuity proof. -/
@[simp]
theorem _root_.ContinuousMonoidHom.coe_mk {A B : Type*} [Monoid A] [TopologicalSpace A] [Monoid B]
    [TopologicalSpace B] (f : A →* B) (hf : Continuous f) : ⇑(⟨f, hf⟩ : A →ₜ* B) = f :=
  rfl

/-- Precomposing the trivial continuous homomorphism with any continuous homomorphism gives the
trivial continuous homomorphism. -/
@[to_additive (attr := simp) /-- Precomposing the zero continuous additive homomorphism with any
continuous additive homomorphism gives the zero continuous additive homomorphism. -/]
theorem _root_.ContinuousMonoidHom.one_comp {A B C : Type*} [Monoid A] [Monoid B] [Monoid C]
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C] (f : A →ₜ* B) :
    (1 : B →ₜ* C).comp f = 1 :=
  ContinuousMonoidHom.toMonoidHom_injective (MonoidHom.one_comp f.toMonoidHom)

/-- The projection of a product `∀ i, A i` of topological monoids onto its `i`-th factor, as a
continuous homomorphism. This is the analogue for products of `ContinuousMonoidHom.fst` and
`ContinuousMonoidHom.snd`. -/
@[to_additive /-- The projection of a product `∀ i, A i` of topological additive monoids onto its
`i`-th factor, as a continuous additive homomorphism. This is the analogue for products of
`ContinuousAddMonoidHom.fst` and `ContinuousAddMonoidHom.snd`. -/]
def _root_.ContinuousMonoidHom.proj {ι : Type*} {A : ι → Type*} [∀ i, Monoid (A i)]
    [∀ i, TopologicalSpace (A i)] (i : ι) : (∀ i, A i) →ₜ* A i :=
  ⟨Pi.evalMonoidHom A i, continuous_apply i⟩

/-- The projection onto the `i`-th factor evaluates a function at `i`. -/
@[to_additive (attr := simp) /-- The projection onto the `i`-th factor evaluates a function at
`i`. -/]
theorem _root_.ContinuousMonoidHom.proj_apply {ι : Type*} {A : ι → Type*} [∀ i, Monoid (A i)]
    [∀ i, TopologicalSpace (A i)] (i : ι) (f : ∀ i, A i) : ContinuousMonoidHom.proj i f = f i :=
  (rfl)

/-- The multiplicative isomorphism underlying a continuous multiplicative isomorphism has the same
underlying function.  This is the `ContinuousMulEquiv` analogue of `RingEquiv.coe_toMulEquiv`. -/
@[to_additive (attr := simp) /-- The additive isomorphism underlying a continuous additive
isomorphism has the same underlying function. -/]
theorem _root_.ContinuousMulEquiv.coe_toMulEquiv {A B : Type*} [Mul A] [TopologicalSpace A] [Mul B]
    [TopologicalSpace B] (f : A ≃ₜ* B) : ⇑(f : A ≃* B) = f :=
  rfl

/-- A topologically embedded continuous group homomorphism is continuously multiplicatively
equivalent to its range. -/
noncomputable def _root_.ContinuousMonoidHom.equivRangeOfIsEmbedding
    {A B : Type*} [Group A] [Group B] [TopologicalSpace A] [TopologicalSpace B]
    (f : A →ₜ* B) (hf : Topology.IsEmbedding f) :
    A ≃ₜ* MonoidHom.range (f : A →* B) :=
  ContinuousMulEquiv.mk' hf.toHomeomorph
    fun x y ↦ Subtype.ext (map_mul f x y)

/-- The equivalence with the range sends an element to its canonical range representative. -/
@[simp]
theorem _root_.ContinuousMonoidHom.equivRangeOfIsEmbedding_apply
    {A B : Type*} [Group A] [Group B] [TopologicalSpace A] [TopologicalSpace B]
    (f : A →ₜ* B) (hf : Topology.IsEmbedding f) (x : A) :
    f.equivRangeOfIsEmbedding hf x =
      (⟨f x, ⟨x, rfl⟩⟩ : MonoidHom.range (f : A →* B)) := by
  apply Subtype.ext
  -- `ContinuousMulEquiv.mk'` reuses the homeomorphism's forward map definitionally; expose that
  -- coercion so the stable application theorem for `IsEmbedding.toHomeomorph` applies.
  change ((hf.toHomeomorph x : Set.range f) : B) = f x
  exact Topology.IsEmbedding.toHomeomorph_apply_coe (f := (f : A → B)) hf x

/-- The inverse equivalence sends a canonical range representative back to its source. -/
@[simp]
theorem _root_.ContinuousMonoidHom.equivRangeOfIsEmbedding_symm_apply
    {A B : Type*} [Group A] [Group B] [TopologicalSpace A] [TopologicalSpace B]
    (f : A →ₜ* B) (hf : Topology.IsEmbedding f) (x : A) :
    (f.equivRangeOfIsEmbedding hf).symm
      (⟨f x, ⟨x, rfl⟩⟩ : MonoidHom.range (f : A →* B)) = x := by
  rw [← f.equivRangeOfIsEmbedding_apply hf]
  exact (f.equivRangeOfIsEmbedding hf).symm_apply_apply x

/-- The homomorphism sends the preimage of a point of its range back to that point. -/
@[simp]
theorem _root_.ContinuousMonoidHom.apply_equivRangeOfIsEmbedding_symm
    {A B : Type*} [Group A] [Group B] [TopologicalSpace A] [TopologicalSpace B]
    (f : A →ₜ* B) (hf : Topology.IsEmbedding f) (u : MonoidHom.range (f : A →* B)) :
    f ((f.equivRangeOfIsEmbedding hf).symm u) = u := by
  obtain ⟨_, x, rfl⟩ := u
  exact congrArg f (f.equivRangeOfIsEmbedding_symm_apply hf x)

/-- The pointwise inverse of a continuous homomorphism into a commutative topological group has
the same kernel. -/
@[to_additive /-- The pointwise negation of a continuous additive homomorphism
into a commutative additive topological group has the same kernel. -/]
theorem _root_.ContinuousMonoidHom.ker_inv {A E : Type*} [Group A] [TopologicalSpace A]
    [CommGroup E] [TopologicalSpace E] [IsTopologicalGroup E] (f : A →ₜ* E) :
    (f⁻¹).ker = f.ker :=
  MonoidHom.ker_inv f.toMonoidHom

/-- Integer powers of continuous homomorphisms into a commutative topological group are computed
pointwise. -/
@[simp]
theorem _root_.ContinuousMonoidHom.zpow_apply {A E : Type*} [Monoid A] [TopologicalSpace A]
    [CommGroup E] [TopologicalSpace E] [IsTopologicalGroup E] (f : A →ₜ* E) (n : ℤ) (a : A) :
    (f ^ n) a = f a ^ n :=
  map_zpow (FunLike.evalMonoidHom (A →ₜ* E) a) f n

-- The three definitions below are exposed: downstream, `TopRep.res` objects taken along them have
-- to be definitionally the ones taken along the bare `Subgroup.subtype`, `Subgroup.inclusion` and
-- `QuotientGroup.mk'`. For `subgroupInclusion h` with `h : H ≤ S` this is what lets the identity
-- of `TopRep.res H.subtype X` serve as the coefficient map of `ContinuousCohomology.resMap` along
-- the inclusion `H ↪ S` (the restriction `TauCeti.ContinuousCohomology.resLE`).
/-- The inclusion of a subgroup, carrying the subspace topology, as a continuous homomorphism. -/
@[expose, to_additive _root_.TauCeti.ContinuousAddMonoidHom.addSubgroupSubtype
  /-- The inclusion of an additive subgroup, carrying the subspace topology, as a continuous
  additive homomorphism. -/]
def subgroupSubtype (S : Subgroup G) : S →ₜ* G where
  __ := S.subtype
  continuous_toFun := continuous_subtypeVal

@[to_additive (attr := simp) _root_.TauCeti.ContinuousAddMonoidHom.coe_addSubgroupSubtype]
theorem coe_subgroupSubtype (S : Subgroup G) : (subgroupSubtype S : S →* G) = S.subtype :=
  (rfl)

@[to_additive (attr := simp) _root_.TauCeti.ContinuousAddMonoidHom.addSubgroupSubtype_apply]
theorem subgroupSubtype_apply (S : Subgroup G) (s : S) : subgroupSubtype S s = (s : G) :=
  (rfl)

/-- The inclusion of a subgroup assembled from `S.subtype` and its continuity is
`subgroupSubtype S`. Not a simp lemma, since restriction functors are stated for the left side; it
is the rewrite to use for its values. -/
@[to_additive _root_.TauCeti.ContinuousAddMonoidHom.mk_subtype_eq_addSubgroupSubtype
  /-- The inclusion of an additive subgroup assembled from `S.subtype` and its continuity is
  `addSubgroupSubtype S`. -/]
theorem mk_subtype_eq_subgroupSubtype (S : Subgroup G) :
    (⟨S.subtype, continuous_subtypeVal⟩ : S →ₜ* G) = subgroupSubtype S :=
  (rfl)

/-- The identity coefficient map is compatible with the continuous inclusion of a subgroup. -/
theorem id_subgroupSubtype_smul (M : Type*) [AddZero M] [SMul G M]
    (S : Subgroup G) (s : S) (m : M) :
    (AddMonoidHom.id M) (subgroupSubtype S s • m) = s • (AddMonoidHom.id M) m :=
  rfl

/-- A continuous homomorphism `φ` compatible with the actions on `M` is compatible with them on
`Additive M` in the form `TauCeti.ContCohomology.explicitMap2` asks of the identity coefficient
map. -/
theorem _root_.ContinuousMonoidHom.id_additive_smul_of_smul_eq {H' G' M' : Type*} [Monoid H']
    [Monoid G'] [TopologicalSpace H'] [TopologicalSpace G'] [Monoid M']
    [MulDistribMulAction H' M'] [MulDistribMulAction G' M'] (φ : H' →ₜ* G')
    (hφ : ∀ (h : H') (m : M'), h • m = φ h • m) (h : H') (m : Additive M') :
    AddMonoidHom.id (Additive M') (φ h • m) = h • AddMonoidHom.id (Additive M') m := by
  simpa using congrArg (@Additive.ofMul M') (hφ h m.toMul).symm

/-- The inclusion of a subgroup into a larger subgroup, both carrying the subspace topology, as a
continuous homomorphism. -/
@[expose, to_additive _root_.TauCeti.ContinuousAddMonoidHom.addSubgroupInclusion
  /-- The inclusion of an additive subgroup into a larger additive subgroup, both carrying the
  subspace topology, as a continuous additive homomorphism. -/]
def subgroupInclusion {H S : Subgroup G} (h : H ≤ S) : H →ₜ* S where
  __ := Subgroup.inclusion h
  continuous_toFun := continuous_subtypeVal.subtype_mk _

@[to_additive (attr := simp) _root_.TauCeti.ContinuousAddMonoidHom.coe_addSubgroupInclusion]
theorem coe_subgroupInclusion {H S : Subgroup G} (h : H ≤ S) :
    (subgroupInclusion h : H →* S) = Subgroup.inclusion h :=
  (rfl)

@[to_additive (attr := simp) _root_.TauCeti.ContinuousAddMonoidHom.addSubgroupInclusion_apply]
theorem subgroupInclusion_apply {H S : Subgroup G} (h : H ≤ S) (x : H) :
    subgroupInclusion h x = Subgroup.inclusion h x :=
  (rfl)

/-- The inclusion of a subgroup into itself is the identity. -/
@[to_additive (attr := simp) _root_.TauCeti.ContinuousAddMonoidHom.addSubgroupInclusion_refl
  /-- The inclusion of an additive subgroup into itself is the identity. -/]
theorem subgroupInclusion_refl (H : Subgroup G) :
    subgroupInclusion (le_refl H) = ContinuousMonoidHom.id H :=
  (rfl)

/-- Inclusions of subgroups compose: including `H` into `S` and then `S` into `T` is including `H`
into `T`. -/
@[to_additive (attr := simp)
  _root_.TauCeti.ContinuousAddMonoidHom.addSubgroupInclusion_comp_addSubgroupInclusion
  /-- Inclusions of additive subgroups compose: including `H` into `S` and then `S` into `T` is
  including `H` into `T`. -/]
theorem subgroupInclusion_comp_subgroupInclusion {H S T : Subgroup G} (hHS : H ≤ S) (hST : S ≤ T) :
    (subgroupInclusion hST).comp (subgroupInclusion hHS) = subgroupInclusion (hHS.trans hST) :=
  (rfl)

/-- The inclusion of a subgroup factors through any larger subgroup. -/
@[to_additive (attr := simp)
  _root_.TauCeti.ContinuousAddMonoidHom.addSubgroupSubtype_comp_addSubgroupInclusion
  /-- The inclusion of an additive subgroup factors through any larger additive subgroup. -/]
theorem subgroupSubtype_comp_subgroupInclusion {H S : Subgroup G} (h : H ≤ S) :
    (subgroupSubtype S).comp (subgroupInclusion h) = subgroupSubtype H :=
  (rfl)

end ContinuousMonoidHom

/-- The inverse conjugation homomorphism of a normal subgroup, with the subspace topology. -/
def _root_.Subgroup.inverseConjugationHom [SeparatelyContinuousMul G] (N : Subgroup G) [N.Normal]
    (g : G) : N →ₜ* N where
  toMonoidHom := (MulAut.conjNormal g⁻¹ : MulAut N).toMonoidHom
  continuous_toFun := continuous_induced_rng.2 <|
    ((IsTopologicalGroup.continuous_conj (G := G) g⁻¹).comp
      continuous_subtypeVal).congr fun n => (MulAut.conjNormal_apply g⁻¹ n).symm

/-- Evaluation of inverse conjugation on a subgroup element. -/
@[simp]
theorem _root_.Subgroup.inverseConjugationHom_apply [SeparatelyContinuousMul G] (N : Subgroup G)
    [N.Normal] (g : G) (n : N) :
    _root_.Subgroup.inverseConjugationHom N g n =
      ⟨g⁻¹ * (n : G) * g, by
        simpa only [inv_inv] using
          (inferInstance : N.Normal).conj_mem (n : G) n.property g⁻¹⟩ := by
  -- `MulAut.conjNormal` is bundled, while the right-hand side exposes its subtype value.
  apply Subtype.ext
  change ((MulAut.conjNormal g⁻¹ : MulAut N) n : G) = _
  simp

/-- Inverse conjugation by `g` on a normal subgroup is `MulAut.conjNormal g⁻¹`. -/
theorem _root_.Subgroup.inverseConjugationHom_apply_eq_conjNormal_inv [SeparatelyContinuousMul G]
    (N : Subgroup G) [N.Normal] (g : G) (n : N) :
    _root_.Subgroup.inverseConjugationHom N g n = MulAut.conjNormal g⁻¹ n :=
  (rfl)

/-- Inverse conjugation by the identity is the identity continuous homomorphism. -/
@[simp]
theorem _root_.Subgroup.inverseConjugationHom_one [SeparatelyContinuousMul G] (N : Subgroup G)
    [N.Normal] :
    _root_.Subgroup.inverseConjugationHom N 1 = ContinuousMonoidHom.id N := by
  ext n
  simp [_root_.Subgroup.inverseConjugationHom_apply]

/-- Inverse conjugation by a product is the reversed composition of inverse conjugations. -/
@[simp]
theorem _root_.Subgroup.inverseConjugationHom_mul [SeparatelyContinuousMul G] (N : Subgroup G)
    [N.Normal] (g h : G) :
    _root_.Subgroup.inverseConjugationHom N (g * h) =
      (_root_.Subgroup.inverseConjugationHom N h).comp
        (_root_.Subgroup.inverseConjugationHom N g) := by
  ext n
  simp [_root_.Subgroup.inverseConjugationHom_apply, mul_assoc]

/-- Inverse conjugation `g⁻¹ * n * g` on a normal subgroup of a topological group is jointly
continuous in `g` and `n`. -/
theorem _root_.Subgroup.continuous_uncurry_inverseConjugationHom [IsTopologicalGroup G]
    (N : Subgroup G) [N.Normal] :
    Continuous fun p : G × N => _root_.Subgroup.inverseConjugationHom N p.1 p.2 := by
  refine continuous_induced_rng.2 ?_
  simp only [Function.comp_def, _root_.Subgroup.inverseConjugationHom_apply]
  fun_prop

/-- The conjugation compatible-pair identity on coefficients. -/
theorem _root_.Subgroup.inverseConjugationHom_smul [SeparatelyContinuousMul G]
    {M : Type*} [AddMonoid M] [DistribMulAction G M] (N : Subgroup G) [N.Normal]
    (g : G) (n : N) (m : M) :
    (DistribSMul.toAddMonoidHom M g)
        (Subgroup.inverseConjugationHom N g n • m) =
      n • (DistribSMul.toAddMonoidHom M g) m := by
  simp only [DistribSMul.toAddMonoidHom_apply, Subgroup.inverseConjugationHom_apply,
    Subgroup.smul_def]
  simp [smul_smul, mul_assoc]

end TauCeti

namespace QuotientTopGroup

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- Evaluation of Mathlib's continuous quotient projection at `g` is the class of `g`. -/
@[to_additive (attr := simp) QuotientTopAddGroup.mk_apply]
theorem mk_apply (N : Subgroup G) [N.Normal] (g : G) : mk N g = (g : G ⧸ N) :=
  (rfl)

/-- The kernel of the continuous projection `QuotientTopGroup.mk N : G →ₜ* G ⧸ N` is `N`. This is
`QuotientGroup.ker_mk'` for the bundled continuous homomorphism. -/
@[to_additive QuotientTopAddGroup.ker_mk
/-- The kernel of the continuous projection `QuotientTopAddGroup.mk N : G →ₜ+ G ⧸ N` is `N`. This is
`QuotientAddGroup.ker_mk'` for the bundled continuous homomorphism. -/]
theorem ker_mk (N : Subgroup G) [N.Normal] : (mk N : G →* G ⧸ N).ker = N := by
  rw [coe_mk, QuotientGroup.ker_mk']

end QuotientTopGroup

namespace Subgroup

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- The inclusion of the fixed-point additive subgroup is equivariant along the continuous
quotient map. This is the compatible-pair form of the quotient action on fixed points. -/
theorem fixedPoints_subtype_quotientMk_smul (N : Subgroup G) [N.Normal]
    {M : Type*} [AddGroup M] [DistribMulAction G M] (g : G)
    (m : FixedPoints.addSubgroup N M) :
    (FixedPoints.addSubgroup N M).subtype (QuotientTopGroup.mk N g • m) =
      g • (FixedPoints.addSubgroup N M).subtype m := by
  simpa only [QuotientTopGroup.mk_apply, QuotientGroup.mk'_apply] using
    N.fixedPoints_subtype_mk'_smul g m

end Subgroup

namespace ContinuousMonoidHom

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- The continuous homomorphism induced on a quotient by a continuous homomorphism that kills
the normal subgroup. -/
def quotientLift {H : Type*} [Monoid H] [TopologicalSpace H] (f : G →ₜ* H) (N : Subgroup G)
    [N.Normal] (hf : N ≤ f.ker) : (G ⧸ N) →ₜ* H where
  toMonoidHom := QuotientGroup.lift N f.toMonoidHom hf
  continuous_toFun := (QuotientGroup.isQuotientMap_mk N).continuous_iff.mpr f.continuous

@[simp]
theorem coe_quotientLift {H : Type*} [Monoid H] [TopologicalSpace H] (f : G →ₜ* H) (N : Subgroup G)
    [N.Normal] (hf : N ≤ f.ker) :
    (quotientLift f N hf : (G ⧸ N) →* H) = QuotientGroup.lift N f.toMonoidHom hf := (rfl)

/-- Evaluation of the quotient lift on a class represented by `x`. -/
@[simp]
theorem quotientLift_mk {H : Type*} [Monoid H] [TopologicalSpace H] (f : G →ₜ* H) (N : Subgroup G)
    [N.Normal] (hf : N ≤ f.ker) (x : G) :
    quotientLift f N hf (x : G ⧸ N) = f x :=
  QuotientGroup.lift_mk' (N := N) (φ := f.toMonoidHom) (HN := hf) x

/-- Composition of the quotient lift with the quotient projection recovers the original map. -/
@[simp]
theorem quotientLift_comp_quotientMk {H : Type*} [Monoid H] [TopologicalSpace H]
    (f : G →ₜ* H) (N : Subgroup G) [N.Normal] (hf : N ≤ f.ker) :
    (quotientLift f N hf).comp (QuotientTopGroup.mk N) = f := by
  ext x
  simp

/-- A continuous homomorphism on the quotient is determined by its values on representatives. -/
theorem quotientLift_unique {H : Type*} [Monoid H] [TopologicalSpace H]
    (f : G →ₜ* H) (N : Subgroup G) [N.Normal] (hf : N ≤ f.ker) (g : (G ⧸ N) →ₜ* H)
    (hg : ∀ x : G, g (x : G ⧸ N) = f x) : g = quotientLift f N hf :=
  ContinuousMonoidHom.ext fun q =>
    QuotientGroup.induction_on q fun x => (hg x).trans (quotientLift_mk f N hf x).symm

/-- The restriction of a continuous homomorphism `f : H → G` to the preimage of a subgroup `U`,
both carrying the subspace topology, as a continuous homomorphism `f⁻¹(U) → U`: the continuous
form of `MonoidHom.subgroupComap`. -/
def subgroupComap {H : Type*} [Group H] [TopologicalSpace H] (f : H →ₜ* G)
    (U : Subgroup G) : U.comap (f : H →* G) →ₜ* U where
  toMonoidHom := (f : H →* G).subgroupComap U
  continuous_toFun := (f.continuous.comp continuous_subtypeVal).subtype_mk _

@[simp]
theorem coe_subgroupComap {H : Type*} [Group H] [TopologicalSpace H] (f : H →ₜ* G)
    (U : Subgroup G) :
    (f.subgroupComap U : U.comap (f : H →* G) →* U) = (f : H →* G).subgroupComap U :=
  (rfl)

@[simp]
theorem subgroupComap_apply_coe {H : Type*} [Group H] [TopologicalSpace H] (f : H →ₜ* G)
    (U : Subgroup G) (x : U.comap (f : H →* G)) : (f.subgroupComap U x : G) = f x :=
  (rfl)

/-- An element of `f⁻¹(U)` acts through `f.subgroupComap U` as its image under `f`. -/
theorem subgroupComap_smul {H : Type*} [Group H] [TopologicalSpace H] (f : H →ₜ* G)
    (U : Subgroup G) {α : Type*} [SMul G α] (x : U.comap (f : H →* G)) (a : α) :
    f.subgroupComap U x • a = f x • a :=
  (rfl)

/-- The kernel of precomposition with the quotient projection contains the subgroup. -/
theorem le_ker_comp_quotientMk {H : Type*} [Monoid H] [TopologicalSpace H]
    {N : Subgroup G} [N.Normal] (g : (G ⧸ N) →ₜ* H) :
    N ≤ ((g.comp (QuotientTopGroup.mk N) : G →* H)).ker := by
  have hcomp : (g.comp (QuotientTopGroup.mk N) : G →* H) =
      (g : (G ⧸ N) →* H).comp (QuotientGroup.mk' N) := MonoidHom.ext fun _ => by simp
  rw [hcomp, ← MonoidHom.comap_ker]
  exact QuotientGroup.le_comap_mk' N _

/-- A continuous homomorphism into a discrete monoid is trivial on an open subgroup. -/
theorem exists_openSubgroup_map_eq_one {H : Type*} [Monoid H] [TopologicalSpace H]
    [DiscreteTopology H] (φ : G →ₜ* H) : ∃ U : OpenSubgroup G, ∀ g ∈ U, φ g = 1 :=
  ⟨⟨φ.toMonoidHom.ker, (isOpen_discrete {1}).preimage φ.continuous_toFun⟩, fun _ hg ↦ hg⟩

end ContinuousMonoidHom

namespace Subgroup

open ContinuousMonoidHom

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- Precomposition with the quotient projection identifies continuous homomorphisms on the
quotient with continuous homomorphisms whose kernels contain the normal subgroup. -/
def quotientContinuousMonoidHomEquiv {H : Type*} [Monoid H] [TopologicalSpace H] (N : Subgroup G)
    [N.Normal] :
    ((G ⧸ N) →ₜ* H) ≃ {f : G →ₜ* H // N ≤ (f : G →* H).ker} where
  toFun g := ⟨g.comp (QuotientTopGroup.mk N), le_ker_comp_quotientMk g⟩
  invFun f := quotientLift f.val N f.property
  left_inv g := (quotientLift_unique (g.comp (QuotientTopGroup.mk N)) N
    (le_ker_comp_quotientMk g) g (by intro x; simp)).symm
  right_inv f := by
    apply Subtype.ext
    exact quotientLift_comp_quotientMk f.val N f.property

/-- Evaluation of the forward quotient homomorphism equivalence. -/
@[simp]
theorem quotientContinuousMonoidHomEquiv_apply_coe
    {H : Type*} [Monoid H] [TopologicalSpace H]
    (N : Subgroup G) [N.Normal] (g : (G ⧸ N) →ₜ* H) :
    ((quotientContinuousMonoidHomEquiv N g :
      {f : G →ₜ* H // N ≤ (f : G →* H).ker}) : G →ₜ* H) =
      g.comp (QuotientTopGroup.mk N) := (rfl)

/-- Evaluation of the inverse quotient homomorphism equivalence. -/
@[simp]
theorem quotientContinuousMonoidHomEquiv_symm_apply {H : Type*} [Monoid H] [TopologicalSpace H]
    (N : Subgroup G) [N.Normal] (f : {f : G →ₜ* H // N ≤ (f : G →* H).ker}) :
    (quotientContinuousMonoidHomEquiv N).symm f = quotientLift f.val N f.property := (rfl)

end Subgroup
