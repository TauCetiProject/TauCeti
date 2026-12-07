/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.OpenSubgroup
public import TauCeti.RingTheory.PolynomialLaw.Determinant.Continuous
public import TauCeti.RingTheory.PolynomialLaw.Determinant.Quotient.Basic
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.GroupTheory.SemidirectProduct
import TauCeti.Algebra.MonoidAlgebra.Exactness
import TauCeti.Algebra.MonoidAlgebra.MapDomain
import TauCeti.RingTheory.PolynomialLaw.Determinant.Reconstruction
import TauCeti.Topology.Algebra.Group.LocallyConstant

/-!
# Determinants on a quotient group and continuity

Let `D` be a `d`-dimensional determinant on the group algebra `A[G]`, over a commutative ring `A`,
and let `H` be a normal subgroup of `G`. Then `D` is the restriction of a determinant on
`A[G ⧸ H]` along `A[G] → A[G ⧸ H]` exactly when its characteristic polynomial is constant on the
cosets of `H`: `χ_D(gh, X) = χ_D(g, X)` for all `g ∈ G` and `h ∈ H`. Equivalently, the kernel
`J(H)` of `A[G] → A[G ⧸ H]` lies in `Ker(D)`, that is `g - gh ∈ Ker(D)` for all `g ∈ G` and
`h ∈ H`.

Agreement of characteristic polynomials only at elements of `G` is enough, because a determinant
on a group algebra is determined by those polynomials (`TauCeti.Determinant.eq_of_charpoly_eq`):
the restrictions of `D` along the two maps `H ⋊ G → G`, `(n, g) ↦ n g` and `(n, g) ↦ g`, have the
same characteristic polynomials at group elements, hence are equal, and the kernel of the second
contains `n - 1`.

For a compact topological group `G` and a discrete ring `A`, this gives **Chenevier's
Lemma 2.33**: `D` is continuous exactly when `J(H) ≤ Ker(D)` for some open normal subgroup `H`,
that is, when `D` factors through the group algebra of the finite group `G ⧸ H`. A continuous
characteristic polynomial with discrete values is locally constant, and on a compact group it is
then constant on the cosets of an open normal subgroup. Neither total disconnectedness of `G` nor
any separation axiom is needed. Conversely, a characteristic polynomial constant on the cosets of
an open subgroup is locally constant, whatever the topology of `A`.

## Main declarations

* `TauCeti.Determinant.ker_mapDomainAlgHom_le_ker_iff_charpoly_mul_eq`,
  `TauCeti.Determinant.exists_comap_mapDomainAlgHom_eq_iff`: `D` factors through `A[G ⧸ H]` if
  and only if its characteristic polynomial is constant on the cosets of `H`.
* `TauCeti.Determinant.ker_mapDomainAlgHom_le_ker_iff`: `J(H) ≤ Ker(D)` if and only if
  `h - 1 ∈ Ker(D)` for every `h ∈ H`.
* `TauCeti.Determinant.isContinuous_of_charpoly_mul_eq`: a determinant whose characteristic
  polynomial is constant on the cosets of an open subgroup is continuous.
* `TauCeti.Determinant.IsContinuous.exists_openNormalSubgroup_charpoly_mul_eq`,
  `TauCeti.Determinant.isContinuous_iff_exists_openNormalSubgroup_charpoly_mul_eq`: over a
  discrete ring, a determinant on a compact group is continuous if and only if its characteristic
  polynomial is constant on the cosets of an open normal subgroup.
* `TauCeti.Determinant.isContinuous_iff_exists_openNormalSubgroup_ker_le`,
  `TauCeti.Determinant.isContinuous_iff_exists_openNormalSubgroup_comap_eq`: over a discrete
  ring, a determinant on a compact group is continuous if and only if it factors through
  `A[G ⧸ H]` for an open normal subgroup `H`.

## References

* [G. Chenevier, *The p-adic analytic space of pseudocharacters of a profinite group and
  pseudorepresentations over arbitrary rings*, Lemma 2.33](https://arxiv.org/abs/0809.0415)
-/

public section

universe u

open Polynomial

namespace TauCeti.Determinant

variable {A : Type u} [CommRing A] {G : Type*} [Group G] {d : ℕ}
  (D : Determinant A (MonoidAlgebra A G) d)

section QuotientGroup

variable {H : Subgroup G} [H.Normal]

/-- If the characteristic polynomial of a determinant on `A[G]` is constant on the cosets of a
normal subgroup `H`, then `h - 1` lies in its kernel for every `h ∈ H`. -/
private theorem of_sub_one_mem_ker_of_charpoly_mul_eq
    (hχ : ∀ g, ∀ h ∈ H, D.charpoly (MonoidAlgebra.of A G (g * h)) =
      D.charpoly (MonoidAlgebra.of A G g))
    {h : G} (hh : h ∈ H) : MonoidAlgebra.of A G h - 1 ∈ D.ker := by
  -- Compare the restrictions of `D` along `μ : (n, g) ↦ n g` and `(n, g) ↦ g` from `A[H ⋊ G]`.
  let μ : H ⋊[MulAut.conjNormal] G →* G :=
    SemidirectProduct.lift H.subtype (MonoidHom.id G) fun g ↦ by ext; simp
  have hof (f : H ⋊[MulAut.conjNormal] G →* G) (p : H ⋊[MulAut.conjNormal] G) :
      MonoidAlgebra.mapDomainAlgHom A A f (MonoidAlgebra.of A _ p) =
        MonoidAlgebra.of A G (f p) := by
    simp
  have heq : D.comap (MonoidAlgebra.mapDomainAlgHom A A μ) =
      D.comap (MonoidAlgebra.mapDomainAlgHom A A SemidirectProduct.rightHom) := by
    refine eq_of_charpoly_eq _ _ fun p ↦ ?_
    -- `μ (n, g) = n g = g (g⁻¹ n g)`, and `g⁻¹ n g ∈ H`.
    have hμ : μ p = p.right * (p.right⁻¹ * p.left * p.right) := by
      conv_lhs => rw [← SemidirectProduct.inl_left_mul_inr_right p]
      simp only [μ, _root_.map_mul, SemidirectProduct.lift_inl, SemidirectProduct.lift_inr,
        Subgroup.coe_subtype, MonoidHom.id_apply]
      group
    rw [charpoly_comap, charpoly_comap, hof, hof, hμ,
      hχ _ _ (Subgroup.Normal.conj_mem' inferInstance _ p.left.property _),
      SemidirectProduct.rightHom_eq_right]
  have hmem : MonoidAlgebra.of A _ (SemidirectProduct.inl ⟨h, hh⟩) - 1 ∈
      (D.comap (MonoidAlgebra.mapDomainAlgHom A A μ)).ker := by
    rw [heq]
    refine D.ker_le_ker_comap _ ((TwoSidedIdeal.mem_ker _).mpr ?_)
    rw [_root_.map_sub, _root_.map_one, hof, SemidirectProduct.rightHom_inl, _root_.map_one,
      sub_self]
  have hsurj : Function.Surjective (MonoidAlgebra.mapDomainAlgHom A A μ) :=
    MonoidAlgebra.mapDomainAlgHom_surjective fun g ↦ ⟨SemidirectProduct.inr g, by simp [μ]⟩
  rw [ker_comap_of_surjective _ hsurj, TwoSidedIdeal.mem_comap, _root_.map_sub, _root_.map_one,
    hof] at hmem
  simpa [μ] using hmem

/-- The kernel `J(H)` of `A[G] → A[G ⧸ H]` lies in `Ker(D)` if and only if `h - 1 ∈ Ker(D)` for
every `h ∈ H`. -/
theorem ker_mapDomainAlgHom_le_ker_iff :
    TwoSidedIdeal.ker (MonoidAlgebra.mapDomainAlgHom A A (QuotientGroup.mk' H)) ≤ D.ker ↔
      ∀ h ∈ H, MonoidAlgebra.of A G h - 1 ∈ D.ker := by
  refine ⟨fun hle h hh ↦ hle ((TwoSidedIdeal.mem_ker _).mpr ?_), fun hH x hx ↦ ?_⟩
  · have hof : MonoidAlgebra.mapDomainAlgHom A A (QuotientGroup.mk' H) (MonoidAlgebra.of A G h) =
        MonoidAlgebra.of A (G ⧸ H) (h : G ⧸ H) := by
      simp
    rw [_root_.map_sub, _root_.map_one, hof, (QuotientGroup.eq_one_iff h).mpr hh, _root_.map_one,
      sub_self]
  -- `J(H)` is generated as a left ideal by the differences `h - 1`, `h ∈ H`.
  have hx' : x ∈ RingHom.ker (MonoidAlgebra.mapDomainRingHom A (QuotientGroup.mk' H)) :=
    (TwoSidedIdeal.mem_ker _).mp hx
  rw [TauCeti.MonoidAlgebra.ker_mapDomainRingHom_eq_span] at hx'
  refine TwoSidedIdeal.mem_asIdeal.mp <| (Ideal.span_le.mpr ?_) hx'
  rintro _ ⟨⟨k, hk⟩, rfl⟩
  rw [QuotientGroup.ker_mk'] at hk
  exact TwoSidedIdeal.mem_asIdeal.mpr (hH k hk)

/-- **A determinant on `A[G]` factors through `A[G ⧸ H]` exactly when its characteristic
polynomial is constant on the cosets of `H`**: the kernel `J(H)` of `A[G] → A[G ⧸ H]` lies in
`Ker(D)` if and only if `χ_D(gh, X) = χ_D(g, X)` for all `g ∈ G` and `h ∈ H`. -/
theorem ker_mapDomainAlgHom_le_ker_iff_charpoly_mul_eq :
    TwoSidedIdeal.ker (MonoidAlgebra.mapDomainAlgHom A A (QuotientGroup.mk' H)) ≤ D.ker ↔
      ∀ g, ∀ h ∈ H, D.charpoly (MonoidAlgebra.of A G (g * h)) =
        D.charpoly (MonoidAlgebra.of A G g) := by
  have hof (g : G) : MonoidAlgebra.mapDomainAlgHom A A (QuotientGroup.mk' H)
      (MonoidAlgebra.of A G g) = MonoidAlgebra.of A (G ⧸ H) (g : G ⧸ H) := by
    simp
  refine ⟨fun hle g h hh ↦ D.charpoly_eq_of_sub_mem_ker (hle ((TwoSidedIdeal.mem_ker _).mpr ?_)),
    fun hχ ↦ D.ker_mapDomainAlgHom_le_ker_iff.mpr fun _ ↦
      D.of_sub_one_mem_ker_of_charpoly_mul_eq hχ⟩
  rw [_root_.map_sub, hof, hof, QuotientGroup.mk_mul_of_mem g hh, sub_self]

/-- A determinant `D` on `A[G]` is the restriction of a determinant on `A[G ⧸ H]` along
`A[G] → A[G ⧸ H]` if and only if its characteristic polynomial is constant on the cosets of `H`.
The determinant on `A[G ⧸ H]` is then unique (`TauCeti.Determinant.comap_injective`). -/
theorem exists_comap_mapDomainAlgHom_eq_iff :
    (∃ D' : Determinant A (MonoidAlgebra A (G ⧸ H)) d,
      D'.comap (MonoidAlgebra.mapDomainAlgHom A A (QuotientGroup.mk' H)) = D) ↔
      ∀ g, ∀ h ∈ H, D.charpoly (MonoidAlgebra.of A G (g * h)) =
        D.charpoly (MonoidAlgebra.of A G g) := by
  rw [exists_comap_eq_iff_ker_le_ker _
      (MonoidAlgebra.mapDomainAlgHom_surjective (QuotientGroup.mk'_surjective H)),
    ker_mapDomainAlgHom_le_ker_iff_charpoly_mul_eq]

end QuotientGroup

section Topology

variable [TopologicalSpace A] [TopologicalSpace G]

/-- A determinant on `A[G]` whose characteristic polynomial is constant on the cosets of an open
subgroup `H` is continuous, whatever the topology of `A`: each coefficient of `g ↦ χ_D(g, X)` is
locally constant. -/
theorem isContinuous_of_charpoly_mul_eq [SeparatelyContinuousMul G] {H : Subgroup G}
    (hH : IsOpen (H : Set G))
    (hχ : ∀ g, ∀ h ∈ H, D.charpoly (MonoidAlgebra.of A G (g * h)) =
      D.charpoly (MonoidAlgebra.of A G g)) :
    D.IsContinuous :=
  isContinuous_iff.2 fun _ ↦ IsLocallyConstant.continuous <|
    TauCeti.isLocallyConstant_of_isOpen_rightTranslationStabilizer <|
      Subgroup.isOpen_mono (fun h hh ↦ TauCeti.mem_rightTranslationStabilizer.2 fun g ↦ by
        rw [hχ g h hh]) hH

variable [DiscreteTopology A] [IsTopologicalGroup G] [CompactSpace G]

/-- Over a discrete ring, the characteristic polynomial of a continuous determinant on a compact
group is constant on the cosets of some open normal subgroup. -/
theorem IsContinuous.exists_openNormalSubgroup_charpoly_mul_eq
    {D : Determinant A (MonoidAlgebra A G) d} (hD : D.IsContinuous) :
    ∃ U : OpenNormalSubgroup G, ∀ g, ∀ h ∈ U.toSubgroup,
      D.charpoly (MonoidAlgebra.of A G (g * h)) = D.charpoly (MonoidAlgebra.of A G g) := by
  obtain ⟨U, F, hF⟩ :=
    (isContinuous_iff_isLocallyConstant_charpoly.1 hD).exists_comp_quotientMk_eq
  refine ⟨U, fun g h hh ↦ ?_⟩
  rw [← congrFun hF (g * h), ← congrFun hF g, Function.comp_apply, Function.comp_apply,
    QuotientGroup.mk_mul_of_mem g hh]

/-- Over a discrete ring, a determinant on a compact group is continuous if and only if its
characteristic polynomial is constant on the cosets of some open normal subgroup. -/
theorem isContinuous_iff_exists_openNormalSubgroup_charpoly_mul_eq :
    D.IsContinuous ↔ ∃ U : OpenNormalSubgroup G, ∀ g, ∀ h ∈ U.toSubgroup,
      D.charpoly (MonoidAlgebra.of A G (g * h)) = D.charpoly (MonoidAlgebra.of A G g) :=
  ⟨IsContinuous.exists_openNormalSubgroup_charpoly_mul_eq,
    fun ⟨U, hU⟩ ↦ D.isContinuous_of_charpoly_mul_eq U.isOpen hU⟩

/-- **Continuity is openness of the kernel** (Chenevier, Lemma 2.33). Over a discrete ring `A`, a
determinant on a compact group `G` is continuous if and only if its kernel contains the kernel
`J(H)` of `A[G] → A[G ⧸ H]` for some open normal subgroup `H`, that is, `g - gh ∈ Ker(D)` for all
`g ∈ G` and `h ∈ H`. -/
theorem isContinuous_iff_exists_openNormalSubgroup_ker_le :
    D.IsContinuous ↔ ∃ U : OpenNormalSubgroup G,
      TwoSidedIdeal.ker (MonoidAlgebra.mapDomainAlgHom A A (QuotientGroup.mk' U.toSubgroup)) ≤
        D.ker := by
  simp_rw [ker_mapDomainAlgHom_le_ker_iff_charpoly_mul_eq]
  exact D.isContinuous_iff_exists_openNormalSubgroup_charpoly_mul_eq

/-- Over a discrete ring `A`, a determinant on a compact group `G` is continuous if and only if it
is the restriction of a determinant on `A[G ⧸ H]`, for some open normal subgroup `H`, along
`A[G] → A[G ⧸ H]`. The quotient `G ⧸ H` is finite. -/
theorem isContinuous_iff_exists_openNormalSubgroup_comap_eq :
    D.IsContinuous ↔ ∃ U : OpenNormalSubgroup G,
      ∃ D' : Determinant A (MonoidAlgebra A (G ⧸ U.toSubgroup)) d,
        D'.comap (MonoidAlgebra.mapDomainAlgHom A A (QuotientGroup.mk' U.toSubgroup)) = D := by
  simp_rw [exists_comap_mapDomainAlgHom_eq_iff]
  exact D.isContinuous_iff_exists_openNormalSubgroup_charpoly_mul_eq

end Topology

end TauCeti.Determinant
