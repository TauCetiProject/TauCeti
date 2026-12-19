/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Intertwining.Center
public import TauCeti.RepresentationTheory.OfMulAction.Coset.Lift
public import TauCeti.RepresentationTheory.RelativeNorm
import TauCeti.GroupTheory.Coset.Basic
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

* `Representation.coe_ofMulActionQuotientMapEquiv_comp_cosetProjection`: the projection induces
  the inclusion of invariants.
* `Representation.coe_ofMulActionQuotientMapEquiv_comp_cosetTransfer`: the transfer induces the
  trace.
* `Representation.cosetTransfer_comp_cosetTransfer`: the transfers compose along a tower.
* `Representation.cosetProjection_comp_cosetTransfer`: projection after transfer is `[U : U']`.
* `Representation.cosetProjection_comp_smul_cosetTransfer`: the normalized transfer is a section
  of the projection.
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

/-- A sum over `U ⧸ U''` is the double sum over `U ⧸ U'` and `U' ⧸ U''` of the cosets of the
products `q.out * r.out` of the chosen representatives, for a tower `U'' ≤ U' ≤ U`. -/
theorem sum_quotient_eq_sum_sum_out_mul {M : Type*} [AddCommMonoid M]
    [Fintype (U' ⧸ U''.subgroupOf U')] [Fintype (U ⧸ U''.subgroupOf U)]
    (h' : U'' ≤ U') (h : U' ≤ U) (F : U ⧸ U''.subgroupOf U → M) :
    ∑ s, F s = ∑ q : U ⧸ U'.subgroupOf U, ∑ r : U' ⧸ U''.subgroupOf U',
      F ((q.out * Subgroup.inclusion h r.out : U) : U ⧸ U''.subgroupOf U) := by
  have hmap : (U''.subgroupOf U').map (Subgroup.inclusion h) = U''.subgroupOf U := by
    rw [← Subgroup.comap_inclusion_subgroupOf h U'', Subgroup.map_comap_eq_self]
    rw [Subgroup.inclusion_range]
    exact Subgroup.comap_mono h'
  have hb := Subgroup.mk_out_mul_map_out_bijective (Subgroup.inclusion_injective h)
    (U''.subgroupOf U')
  -- Generalize the two subgroups of `U`, so that the equalities above can be substituted.
  have key : ∀ R K : Subgroup U, (Subgroup.inclusion h).range = R →
      (U''.subgroupOf U').map (Subgroup.inclusion h) = K →
      ∀ [Fintype (U ⧸ R)] [Fintype (U ⧸ K)] (F : U ⧸ K → M),
      ∑ s, F s = ∑ q : U ⧸ R, ∑ r : U' ⧸ U''.subgroupOf U',
        F ((q.out * Subgroup.inclusion h r.out : U) : U ⧸ K) := by
    intro R K hR hK _ _ F
    subst hR hK
    exact (Fintype.sum_bijective _ hb
      (fun i : (U ⧸ (Subgroup.inclusion h).range) × (U' ⧸ U''.subgroupOf U') ↦
        F ((i.1.out * Subgroup.inclusion h i.2.out : U) :
          U ⧸ (U''.subgroupOf U').map (Subgroup.inclusion h))) F fun _ ↦ rfl).symm.trans
      (Fintype.sum_prod_type _)
  exact key _ _ (Subgroup.inclusion_range h) hmap F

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
  -- The coset of a representative `x.out` in `G ⧸ U''` is the coset of `x`.
  have hout (x : U) :
      ((((x : U ⧸ U''.subgroupOf U).out : U) : G) : G ⧸ U'') = ((x : G) : G ⧸ U'') := by
    have hx := Subgroup.mem_subgroupOf.1
      (QuotientGroup.eq.1 (QuotientGroup.out_eq' (x : U ⧸ U''.subgroupOf U)))
    exact QuotientGroup.eq.2 (by simpa using hx)
  ext1
  simp only [IntertwiningMap.comp_apply, cosetTransfer_single, map_sum, one_mul]
  refine Eq.trans ?_ (sum_quotient_eq_sum_sum_out_mul h' h
    fun s ↦ MonoidAlgebra.single ((s.out : G) : G ⧸ U'') (1 : A)).symm
  exact Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun r _ ↦ by simp [hout]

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
