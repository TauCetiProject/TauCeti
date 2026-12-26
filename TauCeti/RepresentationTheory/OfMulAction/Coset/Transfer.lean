/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.QuotientGroup.Map
public import TauCeti.RepresentationTheory.Intertwining.Center
public import TauCeti.RepresentationTheory.OfMulAction.Coset.Lift
public import TauCeti.RepresentationTheory.RelativeNorm
import TauCeti.RepresentationTheory.Intertwining
import TauCeti.RepresentationTheory.Stabilizer

/-!
# Inclusion and trace of invariants through permutation representations

Let `U' ≤ U` be subgroups of a group `G` (in practice compact open subgroups of a locally
profinite group) and `A` a semiring. When `A` is a commutative ring, through
`V^U = Hom_G(A[G ⧸ U], V)` (`Representation.ofMulActionQuotientMapEquiv`), maps between the
invariants of a representation for `U` and `U'` come from maps between the permutation
representations:

* the projection `A[G ⧸ U'] → A[G ⧸ U]`, `g U' ↦ g U` (`Representation.cosetProjection`), induces
  the inclusion `V^U ⊆ V^{U'}`
  (`Representation.coe_ofMulActionQuotientMapEquiv_comp_cosetProjection`);
* for `U'` of finite index in `U`, the transfer `A[G ⧸ U] → A[G ⧸ U']`,
  `g U ↦ ∑_{u ∈ U ⧸ U'} g u U'` (`Representation.cosetTransfer`), induces the trace
  `tr_{U/U'}(v) = ∑_{u ∈ U ⧸ U'} ρ(u) v`, the relative norm `Representation.relNorm` of `U'` in
  `U` (`Representation.coe_ofMulActionQuotientMapEquiv_comp_cosetTransfer`).

The projection after the transfer is multiplication by the index `[U : U']`
(`Representation.cosetProjection_comp_cosetTransfer`), so `tr_{U/U'} ∘ incl = [U : U']` on `V^U`.
Both maps are transitive along a tower `U'' ≤ U' ≤ U`, without a normality hypothesis
(`Representation.cosetProjection_comp_cosetProjection`,
`Representation.cosetTransfer_comp_cosetTransfer`).

When `[U : U']` is finite and invertible in `A`, the normalized transfer `[U : U']⁻¹ tr` is
therefore a section of the projection, and compressing along this retraction gives the transition
`Z(End_G(A[G ⧸ U'])) → Z(End_G(A[G ⧸ U]))` between the centres of the Hecke algebras
(`Representation.cosetCenterCompress`). It sends `c` to the central element `d` with
`d ∘ p = p ∘ c` for the projection `p`, and the transitions compose.

## Main definitions

* `Representation.cosetProjection`: the projection `A[G ⧸ U'] → A[G ⧸ U]`.
* `Representation.cosetTransfer`: the transfer `A[G ⧸ U] → A[G ⧸ U']`.
* `Representation.cosetCenterCompress`: the transition between the centres of the Hecke algebras
  `End_G(A[G ⧸ U'])` and `End_G(A[G ⧸ U])`.

## Main results

* `Representation.cosetProjection_apply_eq_mapDomain`: for normal subgroups, the projection is the
  map of group algebras of the quotient groups.
* `Representation.coe_ofMulActionQuotientMapEquiv_comp_cosetProjection`: the projection induces
  the inclusion of invariants.
* `Representation.coe_ofMulActionQuotientMapEquiv_comp_cosetTransfer`: the transfer induces the
  trace.
* `Representation.coeff_cosetTransfer`: for `U' ≤ U`, the transfer is the pullback of functions
  along `G ⧸ U' → G ⧸ U`; so it is injective (`Representation.cosetTransfer_injective`). The
  projection is summation along the fibres (`Representation.coeff_cosetProjection`).
* `Representation.cosetTransfer_comp_cosetTransfer`: the transfers compose along a tower.
* `Representation.relNorm_relNorm_apply`: the traces compose along a tower.
* `Representation.cosetProjection_comp_cosetTransfer`: projection after transfer is `[U : U']`.
* `Representation.cosetProjection_comp_smul_cosetTransfer`: the normalized transfer is a section
  of the projection; `Representation.isProj_smul_cosetTransfer_comp_cosetProjection` is the
  resulting averaging idempotent on `A[G ⧸ U']`.
* `Representation.coe_cosetCenterCompress`: the transition is `c ↦ p ∘ c ∘ [U : U']⁻¹ tr`.
* `Representation.cosetCenterCompress_eq_iff`, `Representation.cosetCenterCompress_comp`: the
  transition is characterized by the projection, and every intertwining map
  `A[G ⧸ U'] → A[G ⧸ U]` intertwines it.
* `Representation.cosetCenterCompress_cosetCenterCompress`: the transitions compose.

## References

* D. Treumann and A. Venkatesh, *Functoriality, Smith theory, and the Brauer homomorphism*,
  Ann. of Math. 183 (2016), §2.10, (2.10.1)–(2.10.3), pp. 187–188 (arXiv:1407.2346v1 §2.10).
-/

public section
noncomputable section

namespace Representation

section Semiring

variable {A G : Type*} [Semiring A] [Group G] {U'' U' U : Subgroup G}

variable (A) in
/-- The **projection** `A[G ⧸ U'] → A[G ⧸ U]`, `g U' ↦ g U`, for `U' ≤ U`. -/
def cosetProjection (hU : U' ≤ U) :
    IntertwiningMap (ofMulAction A G (G ⧸ U')) (ofMulAction A G (G ⧸ U)) :=
  (ofMulAction A G (G ⧸ U)).cosetLift U' _ (hU.trans (le_stabilizer_ofMulAction_single_one A U))

@[simp]
theorem cosetProjection_single (hU : U' ≤ U) (g : G) (c : A) :
    cosetProjection A hU (MonoidAlgebra.single (g : G ⧸ U') c) =
      MonoidAlgebra.single (g : G ⧸ U) c := by
  simp [cosetProjection, ofMulAction_single]

/-- For normal subgroups `U' ≤ U`, the projection `A[G ⧸ U'] → A[G ⧸ U]` is the map of group
algebras that the quotient homomorphism `G ⧸ U' → G ⧸ U` induces. -/
theorem cosetProjection_apply_eq_mapDomain [U'.Normal] [U.Normal] (hU : U' ≤ U)
    (x : MonoidAlgebra A (G ⧸ U')) :
    cosetProjection A hU x = MonoidAlgebra.mapDomain (TauCeti.QuotientGroup.mapOfLE hU) x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, MonoidAlgebra.mapDomain_add, hx, hy]
  | single q c =>
    induction q using QuotientGroup.induction_on with | H g =>
    rw [cosetProjection_single, MonoidAlgebra.mapDomain_single, TauCeti.QuotientGroup.mapOfLE_mk]

/-- Projections compose: `A[G ⧸ U''] → A[G ⧸ U'] → A[G ⧸ U]` is the projection. -/
@[simp]
theorem cosetProjection_comp_cosetProjection (h' : U'' ≤ U') (h : U' ≤ U) :
    (cosetProjection A h).comp (cosetProjection A h') = cosetProjection A (h'.trans h) := by
  ext1
  simp

/-- The projection from a subgroup to itself is the identity. -/
@[simp]
theorem cosetProjection_refl :
    cosetProjection A (le_refl U) = IntertwiningMap.id (ofMulAction A G (G ⧸ U)) := by
  ext1
  simp

variable [Fintype (U ⧸ U'.subgroupOf U)]

variable (A U' U) in
/-- The sum `∑_{u ∈ U ⧸ U'} u U'` of the cosets of `U'` contained in `U`, a `U`-invariant vector
of `A[G ⧸ U']`. -/
private def cosetSum : MonoidAlgebra A (G ⧸ U') :=
  relNorm ((ofMulAction A G (G ⧸ U')).comp U.subtype) (U'.subgroupOf U)
    (MonoidAlgebra.single ((1 : G) : G ⧸ U') 1)

private theorem le_stabilizer_cosetSum :
    U ≤ (ofMulAction A G (G ⧸ U')).stabilizer (cosetSum A U' U) := fun u hu ↦ by
  rw [mem_stabilizer, cosetSum]
  have := relNorm_apply_eq_self ((ofMulAction A G (G ⧸ U')).comp U.subtype)
    (H := U'.subgroupOf U)
    (fun h ↦ mem_stabilizer.1
      (le_stabilizer_ofMulAction_single_one A U' (Subgroup.mem_subgroupOf.1 h.property)))
    ⟨u, hu⟩
  rwa [MonoidHom.comp_apply, Subgroup.subtype_apply] at this

variable (A U') in
/-- The **transfer** `A[G ⧸ U] → A[G ⧸ U']`, `g U ↦ ∑_{u ∈ U ⧸ U'} g u U'`, for `U'` of finite
index in `U`. -/
def cosetTransfer : IntertwiningMap (ofMulAction A G (G ⧸ U)) (ofMulAction A G (G ⧸ U')) :=
  (ofMulAction A G (G ⧸ U')).cosetLift U _ le_stabilizer_cosetSum

private theorem cosetTransfer_single_one_eq_cosetSum :
    cosetTransfer A U' (U := U) (MonoidAlgebra.single ((1 : G) : G ⧸ U) 1) = cosetSum A U' U := by
  simp [cosetTransfer]

/-- The transfer sends the coset `g U` to the sum of the cosets `g u U'`, `u ∈ U ⧸ U'`. -/
@[simp]
theorem cosetTransfer_single (g : G) (c : A) :
    cosetTransfer A U' (MonoidAlgebra.single (g : G ⧸ U) c) =
      ∑ q : U ⧸ U'.subgroupOf U, MonoidAlgebra.single ((g * ((q.out : U) : G) : G) : G ⧸ U') c := by
  simp [cosetTransfer, cosetSum, relNorm_apply, ofMulAction_single, Finset.smul_sum,
    Subgroup.smul_def]

/-- **The transfer is pullback of functions**: for `U' ≤ U`, the coefficient of the transfer of `x`
at `g U'` is the coefficient of `x` at `g U`. -/
theorem coeff_cosetTransfer (hU : U' ≤ U) (x : MonoidAlgebra A (G ⧸ U)) (g : G) :
    (cosetTransfer A U' x).coeff (g : G ⧸ U') = x.coeff (g : G ⧸ U) := by
  classical
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single q c =>
    obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective q
    simp only [cosetTransfer_single, MonoidAlgebra.coeff_sum, MonoidAlgebra.coeff_single,
      _root_.sum_apply, Finsupp.single_apply]
    split_ifs with hg
    · -- `g U'` is the coset `h u U'` of exactly one `u ∈ U ⧸ U'`, the class of `h⁻¹ g`.
      have key (r : U ⧸ U'.subgroupOf U) : (g : G ⧸ U') = ((h * ((r.out : U) : G) : G) : _) ↔
          r = ((⟨h⁻¹ * g, QuotientGroup.eq.1 hg.symm⟩ : U) : U ⧸ U'.subgroupOf U) := by
        conv_rhs => rw [← QuotientGroup.out_eq' r, QuotientGroup.eq]
        rw [eq_comm]
        simp [QuotientGroup.eq, Subgroup.mem_subgroupOf, mul_assoc]
      simp only [key, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    · -- A coset `h u U'` with `u ∈ U` lies in `h U`, so it is not `g U'`.
      refine Finset.sum_eq_zero fun r _ ↦ ite_eq_right fun hr ↦ hg ?_
      rw [← QuotientGroup.mk_mul_of_mem h r.out.property]
      exact QuotientGroup.eq.2 (hU (QuotientGroup.eq.1 hr))

/-- **The projection is summation along fibres**: for `U' ≤ U`, the coefficient of the projection
of `x` at `g U` is the sum of the coefficients of `x` at the cosets `g u U'`, `u ∈ U ⧸ U'`. -/
theorem coeff_cosetProjection (hU : U' ≤ U) (x : MonoidAlgebra A (G ⧸ U')) (g : G) :
    (cosetProjection A hU x).coeff (g : G ⧸ U) =
      ∑ q : U ⧸ U'.subgroupOf U, x.coeff ((g * ((q.out : U) : G) : G) : G ⧸ U') := by
  classical
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy, Finset.sum_add_distrib]
  | single q c =>
    obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective q
    -- Exchanging `g` and `h`, this is the coefficient at `h U'` of the transfer of `g U`.
    have := coeff_cosetTransfer hU (MonoidAlgebra.single (g : G ⧸ U) c) h
    simp only [cosetTransfer_single, MonoidAlgebra.coeff_sum, MonoidAlgebra.coeff_single,
      _root_.sum_apply, Finsupp.single_apply] at this
    simp only [cosetProjection_single, MonoidAlgebra.coeff_single, Finsupp.single_apply]
    simpa only [eq_comm] using this.symm

/-- **The transfer is injective**, for `U' ≤ U`: distinct cosets of `U` are sums of disjoint sets of
cosets of `U'`. No index has to be invertible, unlike for the normalized section of the
projection. -/
theorem cosetTransfer_injective (hU : U' ≤ U) :
    Function.Injective (cosetTransfer A U' (U := U)) := fun x y h ↦ by
  ext q
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  rw [← coeff_cosetTransfer hU, h, coeff_cosetTransfer hU]

/-- The transfer from a subgroup to itself is the identity. -/
@[simp]
theorem cosetTransfer_refl [Fintype (U ⧸ U.subgroupOf U)] :
    cosetTransfer A U (U := U) = IntertwiningMap.id (ofMulAction A G (G ⧸ U)) := by
  ext1
  ext q
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  rw [coeff_cosetTransfer le_rfl, IntertwiningMap.id_apply]

/-- **Projection after transfer is the index**: `A[G ⧸ U] → A[G ⧸ U'] → A[G ⧸ U]` is
multiplication by `[U : U']`. -/
theorem cosetProjection_comp_cosetTransfer (hU : U' ≤ U) :
    (cosetProjection A hU).comp (cosetTransfer A U') =
      U'.relIndex U • IntertwiningMap.id (ofMulAction A G (G ⧸ U)) := by
  ext1
  simp only [IntertwiningMap.comp_apply, cosetTransfer_single_one_eq_cosetSum, cosetSum,
    IntertwiningMap.map_relNorm_comp, cosetProjection_single]
  rw [relNorm_apply_of_forall_apply_eq ((ofMulAction A G (G ⧸ U)).comp U.subtype) fun u ↦
      mem_stabilizer.1 (le_stabilizer_ofMulAction_single_one A U u.property)]
  simp [Subgroup.relIndex]

/-- **The transfer is transitive along a tower**: for `U'' ≤ U' ≤ U` of finite relative indices,
`A[G ⧸ U] → A[G ⧸ U'] → A[G ⧸ U'']` is the transfer from `U` to `U''`. No normality or
invertibility of an index is needed. -/
theorem cosetTransfer_comp_cosetTransfer [Fintype (U' ⧸ U''.subgroupOf U')]
    [Fintype (U ⧸ U''.subgroupOf U)] (h' : U'' ≤ U') (h : U' ≤ U) :
    (cosetTransfer A U'' (U := U')).comp (cosetTransfer A U' (U := U)) =
      cosetTransfer A U'' (U := U) := by
  ext1
  ext q
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  rw [IntertwiningMap.comp_apply, coeff_cosetTransfer h', coeff_cosetTransfer h,
    coeff_cosetTransfer (h'.trans h)]

/-- **The trace is transitive**: `tr_{U/U'} (tr_{U'/U''} x) = tr_{U/U''} x` for a vector `x` fixed
by `U''`, for `U'' ≤ U' ≤ U`. -/
theorem relNorm_relNorm_apply {V : Type*} [AddCommMonoid V] [Module A V]
    (ρ : Representation A G V) [Fintype (U' ⧸ U''.subgroupOf U')] [Fintype (U ⧸ U''.subgroupOf U)]
    (h' : U'' ≤ U') (h : U' ≤ U) {x : V}
    (hx : U'' ≤ ρ.stabilizer x) :
    relNorm (ρ.comp U.subtype) (U'.subgroupOf U)
        (relNorm (ρ.comp U'.subtype) (U''.subgroupOf U') x) =
      relNorm (ρ.comp U.subtype) (U''.subgroupOf U) x := by
  let f := ρ.cosetLift U'' x hx
  have hf : f (MonoidAlgebra.single ((1 : G) : G ⧸ U'') 1) = x := by simp [f]
  have key (W : Subgroup G) [Fintype (W ⧸ U''.subgroupOf W)] :
      relNorm (ρ.comp W.subtype) (U''.subgroupOf W) x =
        f (cosetTransfer A U'' (U := W) (MonoidAlgebra.single ((1 : G) : G ⧸ W) 1)) := by
    rw [cosetTransfer_single_one_eq_cosetSum, cosetSum, IntertwiningMap.map_relNorm_comp, hf]
  rw [key U', key U, ← cosetTransfer_comp_cosetTransfer h' h, IntertwiningMap.comp_apply,
    cosetTransfer_single_one_eq_cosetSum (U' := U'), cosetSum, IntertwiningMap.map_relNorm_comp,
    IntertwiningMap.map_relNorm_comp]

end Semiring

section CommRing

variable {A G V : Type*} [CommRing A] [Group G] [AddCommGroup V] [Module A V]
  (ρ : Representation A G V) {U' U : Subgroup G}

/-- **The projection induces the inclusion** `V^U ⊆ V^{U'}`: the `U'`-invariant vector attached to
the intertwining map `A[G ⧸ U'] → A[G ⧸ U] → V` of `v ∈ V^U` is `v` itself. -/
theorem coe_ofMulActionQuotientMapEquiv_comp_cosetProjection (hU : U' ≤ U)
    (v : invariants (ρ.comp U.subtype)) :
    (ρ.ofMulActionQuotientMapEquiv U'
        (((ρ.ofMulActionQuotientMapEquiv U).symm v).comp (cosetProjection A hU)) : V) = v := by
  simp [IntertwiningMap.comp_apply]

variable [Fintype (U ⧸ U'.subgroupOf U)]

/-- **The transfer induces the trace**: the `U`-invariant vector attached to the intertwining map
`A[G ⧸ U] → A[G ⧸ U'] → V` of `v ∈ V^{U'}` is `tr_{U/U'}(v) = ∑_{u ∈ U ⧸ U'} ρ(u) v`. -/
theorem coe_ofMulActionQuotientMapEquiv_comp_cosetTransfer (v : invariants (ρ.comp U'.subtype)) :
    (ρ.ofMulActionQuotientMapEquiv U
        (((ρ.ofMulActionQuotientMapEquiv U').symm v).comp (cosetTransfer A U')) : V) =
      relNorm (ρ.comp U.subtype) (U'.subgroupOf U) v := by
  rw [coe_ofMulActionQuotientMapEquiv_apply, IntertwiningMap.comp_apply,
    cosetTransfer_single_one_eq_cosetSum, cosetSum, IntertwiningMap.map_relNorm_comp]
  simp

end CommRing

section Center

/-! ### The transition between centres of Hecke algebras -/

variable {A G : Type*} [CommSemiring A] [Group G] {U'' U' U : Subgroup G}

/-- The normalized transfer `[U : U']⁻¹ ∑_{u ∈ U ⧸ U'} g u U'` is a section of the projection. -/
theorem cosetProjection_comp_smul_cosetTransfer [Fintype (U ⧸ U'.subgroupOf U)]
    (hU : U' ≤ U) (hu : IsUnit (U'.relIndex U : A)) :
    (cosetProjection A hU).comp (((hu.unit⁻¹ : Aˣ) : A) • cosetTransfer A U') =
      IntertwiningMap.id (ofMulAction A G (G ⧸ U)) := by
  rw [IntertwiningMap.comp_smul, cosetProjection_comp_cosetTransfer, ← Nat.cast_smul_eq_nsmul A,
    smul_smul, IsUnit.val_inv_mul, one_smul]

/-- **The averaging idempotent**: when `[U : U']` is invertible in `A`, the composite
`[U : U']⁻¹ tr ∘ p` of the projection `p : A[G ⧸ U'] → A[G ⧸ U]` and the normalized transfer is a
projector of `A[G ⧸ U']` onto the image of the transfer, a copy of `A[G ⧸ U]`
(`Representation.cosetTransfer_injective`). -/
theorem isProj_smul_cosetTransfer_comp_cosetProjection [Fintype (U ⧸ U'.subgroupOf U)]
    (hU : U' ≤ U) (hu : IsUnit (U'.relIndex U : A)) :
    LinearMap.IsProj (LinearMap.range (cosetTransfer A U' (U := U)).toLinearMap)
      (((hu.unit⁻¹ : Aˣ) : A) • (cosetTransfer A U').comp (cosetProjection A hU)).toLinearMap where
  map_mem x := by
    rw [IntertwiningMap.toLinearMap_smul, LinearMap.smul_apply]
    exact Submodule.smul_mem _ _ ⟨cosetProjection A hU x, rfl⟩
  map_id := by
    rintro _ ⟨x, rfl⟩
    have h := congr(cosetTransfer A U' ($(cosetProjection_comp_smul_cosetTransfer hU hu) x))
    simpa [IntertwiningMap.comp_apply] using h

/-- **The transition between centres of Hecke algebras.** For subgroups `U' ≤ U` with `[U : U']`
finite and invertible in `A`, the projection `A[G ⧸ U'] → A[G ⧸ U]` has the normalized transfer
`g U ↦ [U : U']⁻¹ ∑_{u ∈ U ⧸ U'} g u U'` as a section, and compressing along this retraction is an
`A`-algebra homomorphism from the centre of `End_G(A[G ⧸ U'])` to the centre of
`End_G(A[G ⧸ U])`. -/
noncomputable def cosetCenterCompress [Finite (U ⧸ U'.subgroupOf U)] (hU : U' ≤ U)
    (hu : IsUnit (U'.relIndex U : A)) :
    Subalgebra.center A
        (IntertwiningMap (ofMulAction A G (G ⧸ U')) (ofMulAction A G (G ⧸ U'))) →ₐ[A]
      Subalgebra.center A (IntertwiningMap (ofMulAction A G (G ⧸ U)) (ofMulAction A G (G ⧸ U))) :=
  letI := Fintype.ofFinite (U ⧸ U'.subgroupOf U)
  IntertwiningMap.centerCompress _ _ (cosetProjection_comp_smul_cosetTransfer hU hu)

/-- The transition sends `c` to `p ∘ c ∘ [U : U']⁻¹ tr`, for the projection
`p : A[G ⧸ U'] → A[G ⧸ U]` and the transfer `tr : A[G ⧸ U] → A[G ⧸ U']`. -/
@[simp]
theorem coe_cosetCenterCompress [Fintype (U ⧸ U'.subgroupOf U)] (hU : U' ≤ U)
    (hu : IsUnit (U'.relIndex U : A))
    (c : Subalgebra.center A
      (IntertwiningMap (ofMulAction A G (G ⧸ U')) (ofMulAction A G (G ⧸ U')))) :
    (cosetCenterCompress hU hu c :
        IntertwiningMap (ofMulAction A G (G ⧸ U)) (ofMulAction A G (G ⧸ U))) =
      (cosetProjection A hU).comp
        ((c : IntertwiningMap _ _).comp (((hu.unit⁻¹ : Aˣ) : A) • cosetTransfer A U')) := by
  rw [cosetCenterCompress, IntertwiningMap.coe_centerCompress]
  congr
  exact Subsingleton.elim _ _

variable [Finite (U ⧸ U'.subgroupOf U)]

/-- **The transition is characterized by the projection**: it sends `c` to the central element `d`
with `d ∘ p = p ∘ c`, for the projection `p : A[G ⧸ U'] → A[G ⧸ U]`. -/
theorem cosetCenterCompress_eq_iff (hU : U' ≤ U) (hu : IsUnit (U'.relIndex U : A))
    {c : Subalgebra.center A
      (IntertwiningMap (ofMulAction A G (G ⧸ U')) (ofMulAction A G (G ⧸ U')))}
    {d : Subalgebra.center A
      (IntertwiningMap (ofMulAction A G (G ⧸ U)) (ofMulAction A G (G ⧸ U)))} :
    cosetCenterCompress hU hu c = d ↔
      (d : IntertwiningMap _ _).comp (cosetProjection A hU) =
        (cosetProjection A hU).comp (c : IntertwiningMap _ _) :=
  IntertwiningMap.centerCompress_eq_iff ..

/-- **Intertwining maps `A[G ⧸ U'] → A[G ⧸ U]` intertwine the transition**: `d ∘ χ = χ ∘ c` for
the transition `d` of `c` and every intertwining map `χ`, not only the projection. -/
theorem cosetCenterCompress_comp (hU : U' ≤ U) (hu : IsUnit (U'.relIndex U : A))
    (c : Subalgebra.center A
      (IntertwiningMap (ofMulAction A G (G ⧸ U')) (ofMulAction A G (G ⧸ U'))))
    (χ : IntertwiningMap (ofMulAction A G (G ⧸ U')) (ofMulAction A G (G ⧸ U))) :
    (cosetCenterCompress hU hu c : IntertwiningMap _ _).comp χ = χ.comp (c : IntertwiningMap _ _) :=
  IntertwiningMap.centerCompress_comp ..

/-- **Equal levels give the identity transition.** -/
@[simp]
theorem cosetCenterCompress_refl (hu : IsUnit (U.relIndex U : A))
    (c : Subalgebra.center A
      (IntertwiningMap (ofMulAction A G (G ⧸ U)) (ofMulAction A G (G ⧸ U)))) :
    cosetCenterCompress (le_refl U) hu c = c :=
  (cosetCenterCompress_eq_iff _ hu).2 <| by
    ext1
    simp

/-- **The transitions compose**: the transition from `U''` to `U'` followed by the transition from
`U'` to `U` is the transition from `U''` to `U`. -/
theorem cosetCenterCompress_cosetCenterCompress [Finite (U' ⧸ U''.subgroupOf U')]
    [Finite (U ⧸ U''.subgroupOf U)] (h' : U'' ≤ U') (h : U' ≤ U)
    (hu' : IsUnit (U''.relIndex U' : A)) (hu : IsUnit (U'.relIndex U : A))
    (c : Subalgebra.center A
      (IntertwiningMap (ofMulAction A G (G ⧸ U'')) (ofMulAction A G (G ⧸ U'')))) :
    cosetCenterCompress h hu (cosetCenterCompress h' hu' c) =
      cosetCenterCompress (h'.trans h)
        (by rw [← Subgroup.relIndex_mul_relIndex _ _ _ h' h, Nat.cast_mul]; exact hu'.mul hu)
        c := by
  refine ((cosetCenterCompress_eq_iff (h'.trans h) _).2 ?_).symm
  have h₁ := (cosetCenterCompress_eq_iff h hu (c := cosetCenterCompress h' hu' c)).1 rfl
  have h₂ := (cosetCenterCompress_eq_iff h' hu' (c := c)).1 rfl
  refine IntertwiningMap.ext (LinearMap.ext fun x ↦ ?_)
  have h₃ (y) : cosetProjection A (h'.trans h) y =
      cosetProjection A h (cosetProjection A h' y) := by
    rw [← cosetProjection_comp_cosetProjection h' h, IntertwiningMap.comp_apply]
  simp only [IntertwiningMap.toLinearMap_apply, IntertwiningMap.comp_apply, h₃]
  simpa only [IntertwiningMap.comp_apply] using
    congr($h₁ (cosetProjection A h' x)).trans congr(cosetProjection A h ($h₂ x))

end Center

end Representation
