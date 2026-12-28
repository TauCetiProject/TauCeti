/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Topology.Algebra.ProperAction.Basic
public import Mathlib.Topology.Homeomorph.Quotient
public import TauCeti.GroupTheory.GroupAction.Effective
import TauCeti.Topology.Algebra.ConstMulAction

/-!
# The coarse space of the faithful quotient action

Dividing by the kernel of a permutation action preserves the actual orbit quotient with its
quotient topology. This needs no continuity assumption: the two orbit relations coincide.
If the original group acts by continuous maps, so does the quotient group; for a topological
group acting continuously, or properly, the quotient group acts continuously, or properly, too
(`TauCeti.instContinuousSMulQuotientKerToPermHom`, `TauCeti.instProperSMulQuotientKerToPermHom`).
If `G → N` is a homomorphism whose kernel acts trivially, and `X → Y` is a continuous equivariant
map to a space on which `N` acts properly discontinuously, then the faithful quotient acts properly
discontinuously (`TauCeti.properlyDiscontinuousSMul_quotientKerToPermHom`).
If every orbit map `g ↦ g • x` is continuous and points are closed, the kernel of the action is a
closed subgroup
(`TauCeti.isClosed_ker_toPermHom`), so that for a topological group the faithful quotient is the
quotient by a closed normal subgroup. This holds in particular for a proper action of a group whose
points are closed (`TauCeti.isClosed_ker_toPermHom_of_properSMul`). The properness of the faithful
quotient needs only separately continuous multiplication on `G`.

## References

* A. Adem, J. Leida and Y. Ruan, *Orbifolds and Stringy Topology*, Chapter 1.
-/

public section

namespace TauCeti

open _root_.MulAction

variable (G X : Type*) [Group G] [MulAction G X] [TopologicalSpace X]

/-- A faithful quotient of an action by continuous maps still acts by continuous maps. -/
instance instContinuousConstSMulQuotientKerToPermHom [ContinuousConstSMul G X] :
    ContinuousConstSMul (G ⧸ (toPermHom G X).ker) X where
  continuous_const_smul q := QuotientGroup.induction_on q fun g ↦ by
    simpa only [quotientKerToPermHom_mk_smul] using (continuous_const_smul g : Continuous (g • ·))

/-- **The kernel of an action is closed** when every orbit map `g ↦ g • x` is continuous and points
are closed: it is the intersection of the stabilizers of all points. -/
theorem isClosed_ker_toPermHom [TopologicalSpace G] [T1Space X]
    (h : ∀ x : X, Continuous fun g : G ↦ g • x) : IsClosed ((toPermHom G X).ker : Set G) := by
  rw [ker_toPermHom_eq_iInf_stabilizer, Subgroup.coe_iInf]
  exact isClosed_iInter fun x ↦ isClosed_stabilizer (h x)

/-- **The kernel of a proper action is closed** when the points of the group are closed: the space
acted on is then Hausdorff and every orbit map is continuous. -/
theorem isClosed_ker_toPermHom_of_properSMul [TopologicalSpace G] [T1Space G] [ProperSMul G X] :
    IsClosed ((toPermHom G X).ker : Set G) :=
  have : T2Space X := t2Space_of_properSMul_of_t1Group (G := G)
  isClosed_ker_toPermHom G X fun _ ↦ continuous_id.smul continuous_const

/-- **A faithful quotient of a proper action is proper.** If `G` has separately continuous
multiplication and acts properly on `X`, its quotient `G ⧸ K` by the kernel `K` of the action acts
properly on `X` by `[g] • x = g • x`. -/
instance instProperSMulQuotientKerToPermHom [TopologicalSpace G] [SeparatelyContinuousMul G]
    [ProperSMul G X] : ProperSMul (G ⧸ (toPermHom G X).ker) X where
  -- The map `(q, x) ↦ (q • x, x)` composed with the open quotient map `G × X → (G ⧸ K) × X` is
  -- the proper map `(g, x) ↦ (g • x, x)` of the action of `G`.
  isProperMap_smul_pair := by
    have hq : IsOpenQuotientMap
        (Prod.map (QuotientGroup.mk : G → G ⧸ (toPermHom G X).ker) (id : X → X)) :=
      QuotientGroup.isOpenQuotientMap_mk.prodMap .id
    have hP := ProperSMul.isProperMap_smul_pair (G := G) (X := X)
    exact isProperMap_of_comp_of_surj hq.continuous (hq.continuous_comp_iff.1 hP.continuous) hP
      hq.surjective

variable {G X} in
/-- **Proper discontinuity of the faithful quotient, by comparison.** Let `f : X → Y` be continuous
and equivariant for a homomorphism `φ : G → N`, let `N` act properly discontinuously on `Y`, and
suppose that `ker φ` acts trivially on `X`. Then the faithful quotient of `G` acts properly
discontinuously on `X`, although the kernel of the action of `G` may be infinite. -/
theorem properlyDiscontinuousSMul_quotientKerToPermHom {N Y : Type*} [Group N] [TopologicalSpace Y]
    [SMul N Y] [ProperlyDiscontinuousSMul N Y] (φ : G →* N) (f : X →ₑ[φ] Y) (hf : Continuous f)
    (hφ : φ.ker ≤ (toPermHom G X).ker) :
    ProperlyDiscontinuousSMul (G ⧸ (toPermHom G X).ker) X where
  finite_disjoint_inter_image {K L} hK hL := by
    have hfac : Function.FactorsThrough
        (QuotientGroup.mk : G → G ⧸ (toPermHom G X).ker) φ := fun a b hab ↦
      QuotientGroup.eq.2 (hφ (by rw [MonoidHom.mem_ker, map_mul, map_inv, hab, inv_mul_cancel]))
    have hfin := ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ := N) (hK.image hf)
      (hL.image hf)
    refine (hfin.image (Function.extend φ QuotientGroup.mk fun _ ↦ QuotientGroup.mk 1)).subset ?_
    intro q
    refine QuotientGroup.induction_on q fun g ↦ ?_
    rintro ⟨_, ⟨x, hx, rfl⟩, hxL⟩
    replace hxL : g • x ∈ L := by simpa only [quotientKerToPermHom_mk_smul] using hxL
    exact ⟨φ g, ⟨f (g • x), ⟨f x, ⟨x, hx, rfl⟩, (map_smulₛₗ f g x).symm⟩, ⟨g • x, hxL, rfl⟩⟩,
      hfac.extend_apply _ g⟩

section TopologicalGroup

variable [TopologicalSpace G] [IsTopologicalGroup G]

/-- **A faithful quotient of a continuous action is a continuous action.** If a topological group
`G` acts continuously on `X`, its quotient `G ⧸ K` by the kernel `K` of the action acts
continuously on `X` by `[g] • x = g • x`. -/
instance instContinuousSMulQuotientKerToPermHom [ContinuousSMul G X] :
    ContinuousSMul (G ⧸ (toPermHom G X).ker) X where
  continuous_smul := by
    -- Read through the open quotient map `G × X → (G ⧸ K) × X`, the action is that of `G`.
    rw [← (QuotientGroup.isOpenQuotientMap_mk.prodMap IsOpenQuotientMap.id).continuous_comp_iff]
    exact continuous_smul (M := G)

end TopologicalGroup

/-- Effective reduction of a connected finite smooth action chart preserves its coarse topology.
More generally, every action has the same orbit topology as its faithful quotient. -/
def effectiveOrbitHomeomorph :
    orbitRel.Quotient G X ≃ₜ orbitRel.Quotient (G ⧸ (toPermHom G X).ker) X :=
  Homeomorph.Quotient.congrRight fun x y ↦ (orbitRel_quotientKerToPermHom_iff G X x y).symm

@[simp]
theorem effectiveOrbitHomeomorph_mk (x : X) :
    effectiveOrbitHomeomorph G X (Quotient.mk _ x) = Quotient.mk _ x := (rfl)

@[simp]
theorem effectiveOrbitHomeomorph_symm_mk (x : X) :
    (effectiveOrbitHomeomorph G X).symm (Quotient.mk _ x) = Quotient.mk _ x := (rfl)

@[simp]
theorem effectiveOrbitHomeomorph_toEquiv :
    (effectiveOrbitHomeomorph G X).toEquiv = effectiveOrbitEquiv G X := by
  apply Equiv.ext
  intro q
  induction q using Quotient.inductionOn with
  | h x => exact (effectiveOrbitEquiv_mk G X x).symm

end TauCeti
