/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.ConjAct
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Topology.Algebra.Group.TopologicalAbelianization
public import TauCeti.GroupTheory.GroupAction.ConjAct
public import TauCeti.GroupTheory.GroupAction.Quotient.Basic
public import TauCeti.Topology.Algebra.Group.ClosedSubgroup
public import TauCeti.Topology.Algebra.Group.Subgroup

/-!
# Functoriality of the topological abelianization, and the conjugation action on `N^{ab}`

The topological abelianization `G^{ab} = G ⧸ closure [G, G]` of a topological group `G` is
Mathlib's `TopologicalAbelianization G`. This file adds two pieces of API to it.

**Functoriality.** A continuous homomorphism `f : G →* H` carries the topological closure of the
commutator subgroup of `G` into that of `H`, so it induces a continuous homomorphism
`TopologicalAbelianization.map f hf : G^{ab} →* H^{ab}`, compatible with identities and
composition. When `f` has dense range and is inducing on a subgroup containing both the
commutators of `G` and everything `f` sends into the closed commutators of `H`, the induced map
is injective; this is how the abelianized Weil group of a local field embeds into the abelianized
absolute Galois group.

**The conjugation action.** Let `N` be a normal subgroup of `G`. Conjugation by `G` preserves
`N`, hence its commutator subgroup, hence the topological closure of the latter, so it descends
to an action of `G` on `N^{ab}` by continuous group automorphisms; and an element of `N` acts on
`N^{ab}` trivially, because conjugation by it is an inner automorphism of `N`, so the action
factors through `G ⧸ N`. Both actions are recorded as `MulDistribMulAction` instances, the first
for Mathlib's conjugation type synonym `ConjAct G`, the second for the quotient `G ⧸ N`, and the
action of `G ⧸ N` is jointly continuous. On classes it is `(g : G ⧸ N) • (n : N^{ab}) = g n g⁻¹`,
the convention of `MulAut.conjNormal`.

This is the structure of Labute's relation module in the classification of Demushkin groups: for
a continuous character `χ` of a free pro-`p` group `F`, its kernel `X` is normal, and Labute's
`E = X ⧸ (X, X)` is `TopologicalAbelianization X` with `Γ = F ⧸ X` acting by conjugation
(Labute, §4, p. 121). Labute writes the action as `[y] · [x] = y⁻¹ x y`, which is the *inverse*
of the convention above: his `[y] · [x]` is `[y]⁻¹ • [x]` here (`mk_inv_smul_mk`). His formula
defines a left action when `Γ` is abelian, as it is in his setting (`Γ ≅ Im χ ≤ ℤ_pˣ`); for a
general normal subgroup it is a right action, which is why the instance uses Mathlib's convention
and Labute's action is recovered by precomposing with the inversion of the acting group.

## Main definitions

* `TopologicalAbelianization.map`: the homomorphism `G^{ab} →* H^{ab}` induced by a continuous
  homomorphism `G →* H`.
* `ContinuousMulEquiv.topologicalAbelianizationCongr`: the topological isomorphism
  `G^{ab} ≃ₜ* H^{ab}` induced by a topological group isomorphism `G ≃ₜ* H`.
* The instances `MulDistribMulAction (ConjAct G) (TopologicalAbelianization N)` and
  `MulDistribMulAction (G ⧸ N) (TopologicalAbelianization N)`: conjugation on the topological
  abelianization of a normal subgroup, and its factorization through `G ⧸ N`.

## Main results

* `TopologicalAbelianization.map_mk`, `TopologicalAbelianization.continuous_map`,
  `TopologicalAbelianization.map_id`, `TopologicalAbelianization.map_comp`: the characteristic
  properties of `map`.
* `ContinuousMulEquiv.map_topologicalClosure_commutator`: a topological group isomorphism carries
  the closed commutator subgroup onto the closed commutator subgroup.
* `TopologicalAbelianization.map_surjective`, `TopologicalAbelianization.ker_map_of_surjective`:
  a continuous surjection `f : G →* H` of a compact group onto a Hausdorff group induces a
  surjection `G^{ab} →* H^{ab}` whose kernel is the image of `ker f`, so that `H^{ab}` is the
  quotient of `G^{ab}` by the image of `ker f`.
* `TopologicalAbelianization.map_injective_of_isInducing`: a criterion for `map f hf` to be
  injective when `f` has dense range.
* `TopologicalAbelianization.mk_smul_mk`: the class of `g : G` acts on the class of `n : N` by
  the class of `g * n * g⁻¹`; `TopologicalAbelianization.mk_inv_smul_mk` is Labute's form of
  the same action, the inverse of the class of `g` acting by the class of `g⁻¹ * n * g`.
* `TopologicalAbelianization.toConjAct_smul_eq_self_of_mem`: elements of `N` act trivially on
  `N^{ab}`.
* The instances `ContinuousConstSMul (ConjAct G) (TopologicalAbelianization N)` and
  `ContinuousSMul (G ⧸ N) (TopologicalAbelianization N)`.
* `TopologicalAbelianization.map_inclusion_smul`,
  `TopologicalAbelianization.map_inclusion_quotient_smul`,
  `TopologicalAbelianization.map_inclusion_mk_smul`: for normal `R ≤ N`, the map
  `R^{ab} →* N^{ab}` induced by the inclusion is equivariant for conjugation by `G`, and
  intertwines the actions of `G ⧸ R` and `G ⧸ N` along the canonical map `G ⧸ R →* G ⧸ N`.
* `ContinuousMulEquiv.topologicalAbelianizationCongr_ofSubgroups_smul`: an isomorphism
  `G ≃ₜ* G'` carrying a normal subgroup `H` onto `H'` intertwines conjugation by `g` on `H^{ab}`
  and by its image on `H'^{ab}`.
* `TopologicalAbelianization.topologicalClosure_closure_univ_smul_image_mk_eq_top`: if `N` is
  the closed normal closure of a set `S`, the `(G ⧸ N)`-orbit of the classes of the elements of
  `S` topologically generates `N^{ab}`.

## References

* J. P. Labute, *Classification of Demushkin groups*, Canad. J. Math. 19 (1967), §4.
-/

public section

open scoped commutatorElement

namespace TopologicalAbelianization

section Map

variable {G H K : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [Group K] [TopologicalSpace K] [IsTopologicalGroup K]

/-- A continuous homomorphism carries the topological closure of the commutator subgroup into
the topological closure of the commutator subgroup of the target. -/
theorem topologicalClosure_commutator_le_comap (f : G →* H) (hf : Continuous f) :
    (commutator G).topologicalClosure ≤ (commutator H).topologicalClosure.comap f := by
  rw [← Subgroup.map_le_iff_le_comap]
  refine (f.map_topologicalClosure_le hf _).trans (Subgroup.topologicalClosure_mono ?_)
  rw [map_commutator_eq]
  exact Subgroup.commutator_mono le_top le_top

/-- The homomorphism `G^{ab} →* H^{ab}` between topological abelianizations induced by a
continuous homomorphism `f : G →* H`. -/
def map (f : G →* H) (hf : Continuous f) :
    TopologicalAbelianization G →* TopologicalAbelianization H :=
  QuotientGroup.map _ _ f (topologicalClosure_commutator_le_comap f hf)

/-- `map f hf` sends the class of `x : G` to the class of `f x`. -/
@[simp]
theorem map_mk (f : G →* H) (hf : Continuous f) (x : G) :
    map f hf (x : TopologicalAbelianization G) = (f x : TopologicalAbelianization H) :=
  QuotientGroup.map_mk _ _ _ _ x

/-- `map f hf` after the projection `G → G^{ab}` is the projection `H → H^{ab}` after `f`. -/
@[simp]
theorem map_comp_mk' (f : G →* H) (hf : Continuous f) :
    (map f hf).comp
        (QuotientGroup.mk' (commutator G).topologicalClosure : G →* TopologicalAbelianization G) =
      (QuotientGroup.mk' (commutator H).topologicalClosure :
        H →* TopologicalAbelianization H).comp f :=
  MonoidHom.ext (map_mk f hf)

/-- The homomorphism `G^{ab} →* H^{ab}` induced by a continuous homomorphism is continuous. -/
theorem continuous_map (f : G →* H) (hf : Continuous f) : Continuous (map f hf) := by
  refine (QuotientGroup.isQuotientMap_mk _).continuous_iff.2 ?_
  have h : map f hf ∘ (QuotientGroup.mk : G → TopologicalAbelianization G) =
      QuotientGroup.mk ∘ f := funext (map_mk f hf)
  rw [h]
  exact QuotientGroup.continuous_mk.comp hf

/-- The identity of `G` induces the identity of `G^{ab}`. -/
@[simp]
theorem map_id : map (MonoidHom.id G) continuous_id = MonoidHom.id (TopologicalAbelianization G) :=
  QuotientGroup.monoidHom_ext _ (MonoidHom.ext fun x => map_mk (MonoidHom.id G) continuous_id x)

/-- The topological abelianization is functorial: the map induced by a composite is the
composite of the induced maps. -/
theorem map_comp (g : H →* K) (hg : Continuous g) (f : G →* H) (hf : Continuous f) :
    (map g hg).comp (map f hf) = map (g.comp f) (hg.comp hf) :=
  QuotientGroup.monoidHom_ext _ (MonoidHom.ext fun x => by simp)

/-- The homomorphism between topological abelianizations induced by a continuous surjection is
surjective. -/
theorem map_surjective (f : G →* H) (hf : Continuous f) (hsurj : Function.Surjective f) :
    Function.Surjective (map f hf) :=
  QuotientGroup.map_surjective_of_surjective _ _ f
    ((QuotientGroup.mk'_surjective (commutator H).topologicalClosure).comp hsurj) _

/-- **A criterion for injectivity on topological abelianizations.** Let `f : G →* H` be a
continuous homomorphism with dense range, and let `i : J →* G` be a continuous homomorphism such
that `f ∘ i` is inducing. Suppose that the range of `i` contains every element that `f` sends
into the closed commutator subgroup of `H`. Then the map `G^{ab} → H^{ab}` induced by `f` is
injective.

For example, `G` can be a group carrying a topology finer than the one induced from a dense
embedding into `H`, where `i` is the inclusion of a subgroup on which the two topologies agree. -/
theorem map_injective_of_isInducing {J : Type*} [Group J] [TopologicalSpace J] (f : G →* H)
    (hf : Continuous f) (hd : DenseRange f) (i : J →* G) (hi : Continuous i)
    (hfi : Topology.IsInducing (f ∘ i))
    (hrange : (commutator H).topologicalClosure.comap f ≤ i.range) :
    Function.Injective (map f hf) := by
  -- `f` sends commutators to commutators, so the range of `i` contains the commutator subgroup.
  have hmap : (commutator G).map f ≤ commutator H := by
    rw [map_commutator_eq]
    exact Subgroup.commutator_mono le_top le_top
  have hcomm : commutator G ≤ i.range :=
    ((Subgroup.map_le_iff_le_comap.1 hmap).trans
      (Subgroup.comap_mono (Subgroup.le_topologicalClosure _))).trans hrange
  refine (injective_iff_map_eq_one _).2 fun x hx ↦ ?_
  induction x using QuotientGroup.induction_on with | H g => ?_
  rw [map_mk, QuotientGroup.eq_one_iff] at hx
  rw [QuotientGroup.eq_one_iff]
  obtain ⟨j, rfl⟩ := hrange hx
  -- The image of the commutator subgroup is dense in the closed commutator subgroup of `H`, and
  -- it is the image under `f ∘ i` of the preimage of the commutator subgroup under `i`.
  have himage : f '' (commutator G : Set G) = (f ∘ i) '' (i ⁻¹' (commutator G : Set G)) := by
    rw [Set.image_comp,
      Set.image_preimage_eq_of_subset fun _ hx ↦ MonoidHom.mem_range.1 (hcomm hx)]
  rw [← hd.topologicalClosure_map_commutator, ← SetLike.mem_coe,
    Subgroup.topologicalClosure_coe, Subgroup.coe_map, himage] at hx
  -- Since `f ∘ i` is inducing, `j` lies in the closure of that preimage, so `i j` lies in the
  -- closure of the commutator subgroup of `G`.
  have hj : j ∈ closure (i ⁻¹' (commutator G : Set G)) := by
    rw [hfi.closure_eq_preimage_closure_image]
    exact hx
  rw [← SetLike.mem_coe, Subgroup.topologicalClosure_coe]
  exact map_mem_closure hi hj fun _ hy ↦ hy

/-- A topological group isomorphism `G ≃ₜ* H` carries the closed commutator subgroup of `G` onto
the closed commutator subgroup of `H`. -/
theorem _root_.ContinuousMulEquiv.map_topologicalClosure_commutator (e : G ≃ₜ* H) :
    (commutator G).topologicalClosure.map e.toMulEquiv.toMonoidHom =
      (commutator H).topologicalClosure := by
  have h : (commutator G).map e.toMulEquiv.toMonoidHom = commutator H := by
    rw [map_commutator_eq, MonoidHom.range_eq_top.mpr e.surjective, ← commutator_def]
  apply SetLike.coe_injective
  rw [Subgroup.coe_map, Subgroup.topologicalClosure_coe, Subgroup.topologicalClosure_coe, ← h,
    Subgroup.coe_map]
  exact e.toHomeomorph.image_closure _

/-- A topological group isomorphism `G ≃ₜ* H` induces a topological isomorphism
`G^{ab} ≃ₜ* H^{ab}` between the topological abelianizations. This is the topological analogue of
`MulEquiv.abelianizationCongr`, and the specialisation of `ContinuousMulEquiv.quotientCongr` to
the closed commutator subgroups. -/
def _root_.ContinuousMulEquiv.topologicalAbelianizationCongr (e : G ≃ₜ* H) :
    TopologicalAbelianization G ≃ₜ* TopologicalAbelianization H :=
  e.quotientCongr _ _ e.map_topologicalClosure_commutator

/-- `e.topologicalAbelianizationCongr` sends the class of `x : G` to the class of `e x`. -/
@[simp]
theorem _root_.ContinuousMulEquiv.topologicalAbelianizationCongr_mk (e : G ≃ₜ* H) (x : G) :
    e.topologicalAbelianizationCongr (x : TopologicalAbelianization G) =
      (e x : TopologicalAbelianization H) :=
  e.quotientCongr_mk _ _ _ x

/-- The inverse of `e.topologicalAbelianizationCongr` is `e.symm.topologicalAbelianizationCongr`. -/
@[simp]
theorem _root_.ContinuousMulEquiv.topologicalAbelianizationCongr_symm (e : G ≃ₜ* H) :
    e.topologicalAbelianizationCongr.symm = e.symm.topologicalAbelianizationCongr :=
  ContinuousMulEquiv.ext fun x ↦ QuotientGroup.induction_on x fun h ↦
    e.topologicalAbelianizationCongr.symm_apply_eq.mpr (by simp)

/-- **The kernel of the map induced on abelianizations by a surjection.** For a continuous
surjection `f : G →* H` from a compact group onto a Hausdorff group, the kernel of
`G^{ab} →* H^{ab}` is the image of `ker f` in `G^{ab}`. Compactness is what makes the image of the
closed commutator subgroup of `G` closed, so that it is the closed commutator subgroup of `H`. -/
theorem ker_map_of_surjective [CompactSpace G] [T2Space H] (f : G →* H) (hf : Continuous f)
    (hsurj : Function.Surjective f) :
    (map f hf).ker = f.ker.map (QuotientGroup.mk' (commutator G).topologicalClosure) := by
  have hcomm : (commutator H).topologicalClosure = (commutator G).topologicalClosure.map f := by
    rw [f.map_topologicalClosure hf _ (Subgroup.isClosed_topologicalClosure _).isCompact,
      map_commutator_eq, MonoidHom.range_eq_top.mpr hsurj, ← commutator_def]
  refine Subgroup.comap_injective
    (QuotientGroup.mk'_surjective (commutator G).topologicalClosure) ?_
  have h : (map f hf).comp (QuotientGroup.mk' (commutator G).topologicalClosure) =
      (QuotientGroup.mk' (commutator H).topologicalClosure).comp f :=
    MonoidHom.ext fun x ↦ map_mk f hf x
  rw [Subgroup.comap_map_eq, QuotientGroup.ker_mk', MonoidHom.comap_ker, h, ← MonoidHom.comap_ker,
    QuotientGroup.ker_mk', hcomm, Subgroup.comap_map_eq, sup_comm]

end Map

section Conjugation

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- Conjugation by a fixed element of `G` is continuous on a normal subgroup. -/
instance [SeparatelyContinuousMul G] (N : Subgroup G) [N.Normal] :
    ContinuousConstSMul (ConjAct G) N where
  continuous_const_smul g :=
    continuous_induced_rng.2 ((continuous_const_smul g).comp continuous_subtypeVal)

variable [IsTopologicalGroup G] (N : Subgroup G) [N.Normal]

/-- The topological closure of the commutator subgroup of a normal subgroup `N` is stable under
conjugation by `G`. -/
theorem conjAct_smul_mem_topologicalClosure_commutator (g : ConjAct G) {n : N}
    (hn : n ∈ (commutator N).topologicalClosure) :
    g • n ∈ (commutator N).topologicalClosure := by
  have h := (MulDistribMulAction.toMonoidHom N g).map_topologicalClosure_le
    (continuous_const_smul g) (commutator N)
  refine (h.trans (Subgroup.topologicalClosure_mono ?_))
    (Subgroup.mem_map_of_mem (MulDistribMulAction.toMonoidHom N g) hn)
  rw [map_commutator_eq]
  exact Subgroup.commutator_mono le_top le_top

/-- Conjugation by `G` on a normal subgroup `N` descends to its topological abelianization.
`QuotientGroup.mulDistribMulAction` provides the action by group automorphisms. -/
instance : MulAction.QuotientAction (ConjAct G) (commutator N).topologicalClosure :=
  MulAction.quotientAction_of_smul_mem fun g _ ↦
    conjAct_smul_mem_topologicalClosure_commutator N g

/-- Conjugation by `g : G` on `N^{ab}`, on the class of `n : N`: it is the class of the conjugate
`MulAut.conjNormal g n = g * n * g⁻¹`. -/
-- Not `@[simp]`: Mathlib's `@[simp] MulAction.Quotient.smul_mk` already rewrites the left-hand
-- side to `↑(ConjAct.toConjAct g • n)`, so simpNF rejects this lemma as a simp lemma.
theorem toConjAct_smul_mk (g : G) (n : N) :
    ConjAct.toConjAct g • (n : TopologicalAbelianization N) =
      (MulAut.conjNormal g n : TopologicalAbelianization N) :=
  MulAction.Quotient.smul_mk _ (ConjAct.toConjAct g) n

/-- Each conjugation is continuous on the topological abelianization of `N`. -/
instance : ContinuousConstSMul (ConjAct G) (TopologicalAbelianization N) where
  continuous_const_smul g := by
    refine (QuotientGroup.isQuotientMap_mk _).continuous_iff.2 ?_
    have h : (g • ·) ∘ (QuotientGroup.mk : N → TopologicalAbelianization N) =
        QuotientGroup.mk ∘ (g • ·) := funext (MulAction.Quotient.smul_mk _ g)
    rw [h]
    exact QuotientGroup.continuous_mk.comp (continuous_const_smul g)

/-- **Elements of `N` act trivially on `N^{ab}`**: conjugation by an element of `N` is an inner
automorphism of `N`, which is invisible in a commutative quotient. -/
theorem toConjAct_smul_eq_self_of_mem {g : G} (hg : g ∈ N) (x : TopologicalAbelianization N) :
    ConjAct.toConjAct g • x = x := by
  induction x using QuotientGroup.induction_on with | H x => ?_
  exact (QuotientGroup.mk' (commutator N).topologicalClosure).map_conjNormal_val ⟨g, hg⟩ x

/-- Conjugation by `G ⧸ N` on `N^{ab}`, as a homomorphism to the automorphism group: the
conjugation action of `G` factored through `G ⧸ N`. It is the homomorphism underlying the
`MulDistribMulAction (G ⧸ N) (TopologicalAbelianization N)` instance below (`conjAut_apply`),
whose defining equation is `mk_smul`. -/
def conjAut : G ⧸ N →* MulAut (TopologicalAbelianization N) :=
  QuotientGroup.lift N
    ((MulDistribMulAction.toMulAut (ConjAct G) (TopologicalAbelianization N)).comp
      ConjAct.toConjAct.toMonoidHom)
    fun _ hg => MonoidHom.mem_ker.2 (MulEquiv.ext (toConjAct_smul_eq_self_of_mem N hg))

/-- `conjAut N` sends the class of `g : G` to conjugation by `g` on `N^{ab}`, as an element of
`MulAut (TopologicalAbelianization N)`. -/
theorem conjAut_mk (g : G) :
    conjAut N (g : G ⧸ N) =
      MulDistribMulAction.toMulAut (ConjAct G) (TopologicalAbelianization N)
        (ConjAct.toConjAct g) :=
  QuotientGroup.lift_mk _ _ g

/-- **The conjugation action of `G ⧸ N` on the topological abelianization of `N`.** It is the
action of `G` by conjugation, which factors through `G ⧸ N` because `N` acts trivially
(`toConjAct_smul_eq_self_of_mem`); on classes, `(g : G ⧸ N) • (n : N^{ab}) = g * n * g⁻¹`
(`mk_smul_mk`). -/
instance instMulDistribMulActionQuotient :
    MulDistribMulAction (G ⧸ N) (TopologicalAbelianization N) where
  smul γ x := conjAut N γ x
  one_smul x := congrArg (fun e : MulAut (TopologicalAbelianization N) => e x) (map_one (conjAut N))
  mul_smul γ δ x :=
    congrArg (fun e : MulAut (TopologicalAbelianization N) => e x) (map_mul (conjAut N) γ δ)
  smul_mul _ _ _ := map_mul _ _ _
  smul_one _ := map_one _

/-- Applying the automorphism `conjAut N γ` is the action of `γ : G ⧸ N` on `N^{ab}`. -/
@[simp]
theorem conjAut_apply (γ : G ⧸ N) (x : TopologicalAbelianization N) : conjAut N γ x = γ • x :=
  rfl

/-- The class of `g : G` in `G ⧸ N` acts on `N^{ab}` as conjugation by `g`. -/
-- Not `@[simp]`: the class-level equations `mk_smul_mk` and `mk_inv_smul_mk` are the simp normal
-- form of the action; with this lemma in the simp set they would fail simpNF.
theorem mk_smul (g : G) (x : TopologicalAbelianization N) :
    (g : G ⧸ N) • x = ConjAct.toConjAct g • x := by
  rw [← conjAut_apply, conjAut_mk]
  -- `MulDistribMulAction.toMulAut` applies an element as the automorphism `x ↦ g • x`.
  rfl

/-- **The defining equation of the action of `G ⧸ N` on `N^{ab}`**: the class of `g` sends the
class of `n` to the class of `g * n * g⁻¹`. -/
@[simp]
theorem mk_smul_mk (g : G) (n : N) :
    (g : G ⧸ N) • (n : TopologicalAbelianization N) =
      (MulAut.conjNormal g n : TopologicalAbelianization N) := by
  rw [mk_smul, toConjAct_smul_mk]

/-- **Labute's form of the action** (§4 Definition, p. 121): the inverse of the class of `y`
sends the class of `x` to the class of `y⁻¹ * x * y`. Labute's `[y] · [x] = y⁻¹ x y` is thus
`(y : G ⧸ N)⁻¹ • [x]` in the convention of `mk_smul_mk`; the two agree up to the inversion of
the acting group, and Labute's formula is itself a left action when `G ⧸ N` is abelian. -/
@[simp]
theorem mk_inv_smul_mk (g : G) (n : N) :
    (g : G ⧸ N)⁻¹ • (n : TopologicalAbelianization N) =
      ((⟨g⁻¹ * n * g, ‹N.Normal›.conj_mem' n n.property g⟩ : N) : TopologicalAbelianization N) := by
  rw [← QuotientGroup.mk_inv, mk_smul_mk]
  exact congrArg _ (Subtype.ext (by simp))

/-- The conjugation action of `G ⧸ N` on `N^{ab}` is jointly continuous. -/
instance : ContinuousSMul (G ⧸ N) (TopologicalAbelianization N) where
  continuous_smul := by
    rw [← (QuotientGroup.isOpenQuotientMap_mk.prodMap
      QuotientGroup.isOpenQuotientMap_mk).continuous_comp_iff]
    have h : (fun p : (G ⧸ N) × TopologicalAbelianization N => p.1 • p.2) ∘
        Prod.map QuotientGroup.mk QuotientGroup.mk =
          QuotientGroup.mk ∘ fun p : G × N => MulAut.conjNormal p.1 p.2 :=
      funext fun p => mk_smul_mk N p.1 p.2
    rw [h]
    refine QuotientGroup.continuous_mk.comp (continuous_induced_rng.2 ?_)
    simp only [Function.comp_def, MulAut.conjNormal_apply]
    exact IsTopologicalGroup.continuous_conj_prod.comp
      (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))

variable {R : Subgroup G} [R.Normal] {N}

omit [N.Normal] in
/-- **An element of `⁅N, N⁆` has trivial class in `N^{ab}`**: `⁅N, N⁆` is the image of the
commutator subgroup of `N`, which the topological abelianization kills. -/
@[simp]
theorem mk_eq_one_of_mem_commutator {r : G} (hrN : r ∈ N) (hr : r ∈ ⁅N, N⁆) :
    ((⟨r, hrN⟩ : N) : TopologicalAbelianization N) = 1 := by
  rw [← N.map_subtype_commutator] at hr
  obtain ⟨s, hs, rfl⟩ := hr
  exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.le_topologicalClosure _ hs)

omit [N.Normal] in
/-- An element of `⁅N, N⁆` has zero class in `N^{ab}`, written additively. Not a simp lemma:
simp derives it from `TopologicalAbelianization.mk_eq_one_of_mem_commutator` and `ofMul_one`. -/
theorem ofMul_mk_eq_zero_of_mem_commutator {r : G} (hrN : r ∈ N) (hr : r ∈ ⁅N, N⁆) :
    Additive.ofMul ((⟨r, hrN⟩ : N) : TopologicalAbelianization N) = 0 :=
  ofMul_eq_zero.mpr (mk_eq_one_of_mem_commutator hrN hr)

/-- For normal subgroups `R ≤ N`, the map `R^{ab} →* N^{ab}` induced by the inclusion is
equivariant for conjugation by `G`. -/
theorem map_inclusion_smul (h : R ≤ N) (g : ConjAct G) (x : TopologicalAbelianization R) :
    map (Subgroup.inclusion h) (Subgroup.continuous_inclusion h) (g • x) =
      g • map (Subgroup.inclusion h) (Subgroup.continuous_inclusion h) x := by
  induction x using QuotientGroup.induction_on with | H x => ?_
  rw [MulAction.Quotient.smul_mk, map_mk, map_mk, MulAction.Quotient.smul_mk,
    Subgroup.inclusion_conj_smul]

/-- For normal subgroups `R ≤ N`, the map `R^{ab} →* N^{ab}` induced by the inclusion
intertwines the actions of `G ⧸ R` and `G ⧸ N` along the canonical map `G ⧸ R →* G ⧸ N`. -/
theorem map_inclusion_quotient_smul (h : R ≤ N) (γ : G ⧸ R) (x : TopologicalAbelianization R) :
    map (Subgroup.inclusion h) (Subgroup.continuous_inclusion h) (γ • x) =
      QuotientGroup.map R N (MonoidHom.id G) (h.trans (Subgroup.comap_id N).ge) γ •
        map (Subgroup.inclusion h) (Subgroup.continuous_inclusion h) x := by
  induction γ using QuotientGroup.induction_on with | H g => ?_
  rw [QuotientGroup.map_mk, MonoidHom.id_apply, mk_smul, mk_smul, map_inclusion_smul]

/-- For normal subgroups `R ≤ N`, the map `R^{ab} →* N^{ab}` induced by the inclusion
intertwines the actions of `G ⧸ R` and `G ⧸ N`, on the class of `g : G`. -/
theorem map_inclusion_mk_smul (h : R ≤ N) (g : G) (x : TopologicalAbelianization R) :
    map (Subgroup.inclusion h) (Subgroup.continuous_inclusion h) ((g : G ⧸ R) • x) =
      (g : G ⧸ N) • map (Subgroup.inclusion h) (Subgroup.continuous_inclusion h) x := by
  rw [map_inclusion_quotient_smul, QuotientGroup.map_mk, MonoidHom.id_apply]

/-- **Conjugation commutes with the isomorphism of abelianizations induced by an isomorphism.** A
topological group isomorphism `e : G ≃ₜ* G'` carrying a normal subgroup `H` onto the normal
subgroup `H'` intertwines conjugation by `g` on `H^{ab}` and conjugation by `e g` on `H'^{ab}`. -/
theorem _root_.ContinuousMulEquiv.topologicalAbelianizationCongr_ofSubgroups_smul {G' : Type*}
    [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G'] (e : G ≃ₜ* G') {H : Subgroup G}
    {H' : Subgroup G'} (eH : H.map e.toMulEquiv.toMonoidHom = H') [H.Normal] [H'.Normal] (g : G)
    (x : TopologicalAbelianization H) :
    (e.ofSubgroups H H' eH).topologicalAbelianizationCongr (ConjAct.toConjAct g • x) =
      ConjAct.toConjAct (e g) • (e.ofSubgroups H H' eH).topologicalAbelianizationCongr x := by
  induction x using QuotientGroup.induction_on with | H h => ?_
  rw [MulAction.Quotient.smul_mk, ContinuousMulEquiv.topologicalAbelianizationCongr_mk,
    ContinuousMulEquiv.topologicalAbelianizationCongr_mk, MulAction.Quotient.smul_mk]
  refine congrArg _ (Subtype.ext ?_)
  rw [ContinuousMulEquiv.coe_ofSubgroups_apply, ConjAct.Subgroup.val_conj_smul,
    ConjAct.Subgroup.val_conj_smul, ContinuousMulEquiv.coe_ofSubgroups_apply,
    ConjAct.toConjAct_smul, ConjAct.toConjAct_smul, map_mul, map_mul, map_inv]

end Conjugation

section Generation

open scoped Pointwise

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {N : Subgroup G}
  [N.Normal]

/-- **Generators of a closed normal closure generate its abelianization as a module.** If `N` is
the closed normal closure of `S`, then the `(G ⧸ N)`-orbit of the classes of the elements of `S`
topologically generates `N^{ab}`: the conjugates of `S` generate a dense subgroup of `N`, and
conjugation by `g` on a class is the action of the class of `g` in `G ⧸ N`. -/
theorem topologicalClosure_closure_univ_smul_image_mk_eq_top {S : Set G}
    (hS : (Subgroup.normalClosure S).topologicalClosure = N) :
    Subgroup.topologicalClosure (Subgroup.closure ((Set.univ : Set (G ⧸ N)) •
      ((QuotientGroup.mk : N → TopologicalAbelianization N) '' (Subtype.val ⁻¹' S)))) = ⊤ := by
  set H := Subgroup.closure ((Set.univ : Set (G ⧸ N)) •
    ((QuotientGroup.mk : N → TopologicalAbelianization N) '' (Subtype.val ⁻¹' S)))
  have hSN : Subgroup.normalClosure S ≤ N := hS ▸ Subgroup.le_topologicalClosure _
  -- The class of every element of the normal closure of `S` lies in `H`.
  have hmem (x : G) (hx : x ∈ Subgroup.normalClosure S) (hxN : x ∈ N) :
      ((⟨x, hxN⟩ : N) : TopologicalAbelianization N) ∈ H := by
    induction hx using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨a, ha, hax⟩ := Group.mem_conjugatesOfSet_iff.1 hx
      obtain ⟨g, rfl⟩ := isConj_iff.1 hax
      have haN : a ∈ N := hSN (Subgroup.subset_normalClosure ha)
      have : (⟨g * a * g⁻¹, hxN⟩ : N) = MulAut.conjNormal g ⟨a, haN⟩ :=
        Subtype.ext (MulAut.conjNormal_apply g ⟨a, haN⟩).symm
      rw [this, ← mk_smul_mk]
      exact Subgroup.subset_closure (Set.smul_mem_smul (Set.mem_univ _) ⟨⟨a, haN⟩, ha, rfl⟩)
    | one =>
      have : (⟨1, hxN⟩ : N) = 1 := Subtype.ext rfl
      rw [this, QuotientGroup.mk_one]
      exact H.one_mem
    | mul x y hxc hyc hx hy =>
      have : (⟨x * y, hxN⟩ : N) = ⟨x, hSN hxc⟩ * ⟨y, hSN hyc⟩ := Subtype.ext rfl
      rw [this, QuotientGroup.mk_mul]
      exact H.mul_mem (hx _) (hy _)
    | inv x hxc hx =>
      have : (⟨x⁻¹, hxN⟩ : N) = ⟨x, hSN hxc⟩⁻¹ := Subtype.ext rfl
      rw [this, QuotientGroup.mk_inv]
      exact H.inv_mem (hx _)
  -- The normal closure of `S` is dense in `N`, and `mk : N → N^{ab}` is a continuous surjection.
  have hdense : Dense ((Subtype.val : N → G) ⁻¹' (Subgroup.normalClosure S : Set G)) :=
    (Subgroup.dense_preimage_val_iff_le_topologicalClosure hSN).2 hS.ge
  have himage := (QuotientGroup.mk'_surjective
    (commutator N).topologicalClosure).denseRange.dense_image QuotientGroup.continuous_mk hdense
  have hsub : QuotientGroup.mk' (commutator N).topologicalClosure ''
      ((Subtype.val : N → G) ⁻¹' (Subgroup.normalClosure S : Set G)) ⊆ (H : Set _) := by
    rintro _ ⟨y, hy, rfl⟩
    exact hmem y hy y.property
  rw [eq_top_iff, ← SetLike.coe_subset_coe, Subgroup.coe_top, Subgroup.topologicalClosure_coe]
  exact fun x _ ↦ (himage.mono hsub) x

end Generation

end TopologicalAbelianization
