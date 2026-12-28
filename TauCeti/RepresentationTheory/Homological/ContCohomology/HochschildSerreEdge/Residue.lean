/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.HochschildSerreEdge.Cup
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Product.Comm
import TauCeti.RepresentationTheory.Homological.ContCohomology.HochschildSerreEdge.Exact

/-!
# The residue along a degree-one class

Let `N` be a compact normal subgroup of a topological group `G`, let `M` and `A` be topological
`G`-modules, and let `μ : M × A → P` be an equivariant pairing with values in a discrete
`G`-module. A class `y ∈ H¹(G, M)` gives a `G ⧸ N`-equivariant map

```text
A ^ N → H¹(N, P),      a ↦ res y ⌣ a.
```

If this map is bijective and `H²(N, P) = 0`, the Hochschild–Serre edge map becomes a homomorphism
`∂_y : H²(G, P) → H¹(G ⧸ N, A ^ N)`, the *residue along `y`*. It satisfies
`∂_y (y ⌣ inf x) = x` on products with `y`, it vanishes on the classes inflated from `G ⧸ N`, and,
for profinite `G`, only on those. It depends on `y` only through its restriction to `N`.

For the decomposition group `G` of a place over a discrete valuation, its inertia group `N`, and
the Kummer class `y` of a uniformizer, this is the residue map of Galois cohomology.

## Main definitions

* `TauCeti.ContCohomology.resCupInvariants`: the map `a ↦ res y ⌣ a`.
* `TauCeti.ContCohomology.edgeResidue`: the residue along `y`.

## Main statements

* `TauCeti.ContCohomology.resCupInvariants_bijective_iff`: for trivial coefficients, `res y ⌣ -` is
  bijective when every continuous homomorphism `N → P` is `n ↦ μ (y n) a` for a unique `a`.
* `TauCeti.ContCohomology.edgeResidue_explicitCup11_explicitInfl1`: `∂_y (y ⌣ inf x) = x`.
* `TauCeti.ContCohomology.edgeResidue_explicitCup11_explicitInfl1_left`:
  `∂_y (inf x ⌣ y) = -x`, for the opposite pairing.
* `TauCeti.ContCohomology.edgeResidue_eq_zero_iff`: for profinite `G`, the kernel of `∂_y` is the
  image of inflation.
* `TauCeti.ContCohomology.edgeResidue_congr`: `∂_y` depends only on the restriction of `y` to `N`.

## References

* G. Hochschild and J-P. Serre, *Cohomology of group extensions*, Trans. AMS 74 (1953), 110–134.
* J.-P. Serre, *Galois Cohomology*, Ch. II, Appendix.
-/

public section

namespace TauCeti.ContCohomology

universe uG uM uA uP

variable {G : Type uG} [Group G] [TopologicalSpace G]
  {M : Type uM} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [DistribMulAction G M] [ContinuousSMul G M]
  {A : Type uA} [AddCommGroup A] [TopologicalSpace A] [DistribMulAction G A]
  {P : Type uP} [AddCommGroup P] [TopologicalSpace P] [IsTopologicalAddGroup P]
    [DistribMulAction G P] [ContinuousSMul G P]
  (N : Subgroup G) [N.Normal]
  (μ : M →+ A →+ P) (hμ : Continuous fun p : M × A => μ p.1 p.2)
  (hequiv : ∀ (g : G) (m : M) (a : A), μ (g • m) (g • a) = g • μ m a)

section Map

variable [IsTopologicalGroup G]

/-- The `G ⧸ N`-equivariant map `A ^ N → H¹(N, P)`, `a ↦ res y ⌣ a`, given by the cup product
over `N` with the restriction of a class `y ∈ H¹(G, M)`. -/
noncomputable def resCupInvariants (y : H1 G M) :
    FixedPoints.addSubgroup N A →+[G ⧸ N] DiscreteH1 N P :=
  pairingLeft (discreteH1PairingRight N μ hμ hequiv)
    (discreteH1PairingRight_quotient_smul N μ hμ hequiv)
    (h1ConjInvariantsEquivH0 G M N (explicitResConj1 G M N y))

/-- `resCupInvariants` is the `(1, 0)` cup product over `N` with the restriction of `y`. -/
theorem resCupInvariants_apply (y : H1 G M) (a : FixedPoints.addSubgroup N A) :
    resCupInvariants N μ hμ hequiv y a = (discreteH1Equiv N P).symm
      (explicitCup10 N M A P μ hμ (fun n => hequiv n) (explicitRes1 G M N y) a) := by
  simp [resCupInvariants]

variable {N} in
/-- `resCupInvariants` depends on `y` only through its restriction to `N`. -/
theorem resCupInvariants_congr {y y' : H1 G M}
    (h : explicitRes1 G M N y = explicitRes1 G M N y') :
    resCupInvariants N μ hμ hequiv y = resCupInvariants N μ hμ hequiv y' :=
  DFunLike.ext _ _ fun a => by rw [resCupInvariants_apply, resCupInvariants_apply, h]

/-- For `N` compact and `P` discrete, `resCupInvariants` is continuous. -/
theorem continuous_resCupInvariants [CompactSpace N] [DiscreteTopology P] (y : H1 G M) :
    Continuous (resCupInvariants N μ hμ hequiv y) :=
  continuous_pairingLeft _ _ (continuous_discreteH1PairingRight N μ hμ hequiv) _

/-- **When `N` acts trivially on `P`, bijectivity of `a ↦ res y ⌣ a` is a duality statement**: if
the cocycle `c` represents the restriction of `y` to `N`, it says that every continuous homomorphism
`N → P` is `n ↦ μ (c n) a` for a unique `a` in `A ^ N`. -/
theorem resCupInvariants_bijective_iff (hP : ∀ (n : N) (p : P), n • p = p) {y : H1 G M}
    {c : Z1 N M} (hc : (c : H1 N M) = explicitRes1 G M N y) :
    Function.Bijective (resCupInvariants N μ hμ hequiv y) ↔
      ∀ φ : N →ₜ* Multiplicative P, ∃! a : FixedPoints.addSubgroup N A,
        ∀ n, μ ((c : N → M) n) a = (φ n).toAdd := by
  let e := ((discreteH1Equiv N P).trans (H1EquivOfSmulEqSelf hP)).toEquiv.trans Additive.toMul
  rw [← e.bijective.of_comp_iff' (f := e), Function.bijective_iff_existsUnique]
  refine forall_congr' fun φ ↦ existsUnique_congr fun a ↦ ?_
  have h (n : N) : e (resCupInvariants N μ hμ hequiv y a) n =
      Multiplicative.ofAdd (μ ((c : N → M) n) a) := by
    refine (congrArg (fun z ↦ (H1EquivOfSmulEqSelf hP z).toMul n) ((congrArg _
      (resCupInvariants_apply N μ hμ hequiv y a)).trans
        ((discreteH1Equiv N P).apply_symm_apply _))).trans ?_
    rw [← hc, explicitCup10_mk, H1EquivOfSmulEqSelf_mk, Z1EquivOfSmulEqSelf_apply]
    exact congrArg (fun b ↦ Multiplicative.ofAdd (μ ((c : N → M) n) b)) (a.property n)
  refine DFunLike.ext_iff.trans (forall_congr' fun n ↦ ?_)
  rw [Function.comp_apply, h, ← ofAdd_toAdd (φ n)]
  exact Multiplicative.ofAdd.injective.eq_iff

end Map

variable [IsTopologicalGroup G] [IsTopologicalAddGroup A] [ContinuousSMul G A]
  [CompactSpace N] [DiscreteTopology P] [Subsingleton (H2 N P)]
  {y : H1 G M} (hy : Function.Bijective (resCupInvariants N μ hμ hequiv y))

/-- **The residue along a class `y ∈ H¹(G, M)`**, for which `a ↦ res y ⌣ a` is a bijection
`A ^ N ≃ H¹(N, P)`, when `H²(N, P) = 0`: the Hochschild–Serre edge map on `H²(G, P)`, followed by
the inverse of this bijection on coefficients. -/
noncomputable def edgeResidue : H2 G P →+ H1 (G ⧸ N) (FixedPoints.addSubgroup N A) :=
  ((explicitCoeff1Equiv (G ⧸ N) _ (AddEquiv.ofBijective (resCupInvariants N μ hμ hequiv y) hy)
    (continuous_resCupInvariants N μ hμ hequiv y) continuous_of_discreteTopology
    fun g a => map_smul (resCupInvariants N μ hμ hequiv y) g a).symm.toAddMonoidHom.comp
      (hochschildSerreEdge G P N)).comp
        ((AddMonoidHom.id (H2 G P)).codRestrict (explicitRes2 G P N).ker
          fun _ => AddMonoidHom.mem_ker.2 (Subsingleton.elim _ _))

/-- The residue of `z` along `y` is `x` exactly when the edge map sends `z` to the image of `x`
under `a ↦ res y ⌣ a`. -/
theorem edgeResidue_eq_iff {z : H2 G P} {x : H1 (G ⧸ N) (FixedPoints.addSubgroup N A)} :
    edgeResidue N μ hμ hequiv hy z = x ↔
      hochschildSerreEdge G P N ⟨z, AddMonoidHom.mem_ker.2 (Subsingleton.elim _ _)⟩ =
        explicitCoeff1 (G ⧸ N) _ (resCupInvariants N μ hμ hequiv y)
          (continuous_resCupInvariants N μ hμ hequiv y) x := by
  refine (AddEquiv.symm_apply_eq _).trans (Eq.congr_right ?_)
  induction x using QuotientAddGroup.induction_on with | _ c => ?_
  refine (explicitCoeff1Equiv_mk ..).trans ((explicitCoeff1_mk ..).trans ?_).symm
  -- both sides are the class of the composite of `c` with `resCupInvariants`; the coefficient maps
  -- agree by definition, as `AddEquiv.ofBijective` does not change the underlying function
  rfl

/-- **The residue of a product with `y`**: `∂_y (y ⌣ inf x) = x`. -/
@[simp]
theorem edgeResidue_explicitCup11_explicitInfl1
    (x : H1 (G ⧸ N) (FixedPoints.addSubgroup N A)) :
    edgeResidue N μ hμ hequiv hy
      (explicitCup11 G M A P μ hμ hequiv y (explicitInfl1 G A N x)) = x := by
  rw [edgeResidue_eq_iff, hochschildSerreEdge_explicitCup11_explicitInfl1, explicitCup01_apply]
  simp only [resCupInvariants]

/-- **The residue of a product with `y` on the right**: `∂_y (inf x ⌣ y) = -x`, the product being
formed with the opposite of the pairing `μ`. -/
@[simp]
theorem edgeResidue_explicitCup11_explicitInfl1_left
    (x : H1 (G ⧸ N) (FixedPoints.addSubgroup N A)) :
    edgeResidue N μ hμ hequiv hy
      (explicitCup11 G A M P μ.flip (μ.continuous_flip hμ) (μ.flip_map_smul hequiv)
        (explicitInfl1 G A N x) y) = -x := by
  have h := edgeResidue_explicitCup11_explicitInfl1 N μ hμ hequiv hy x
  rwa [explicitCup11_eq_neg_flip, map_neg, neg_eq_iff_eq_neg] at h

/-- The residue along `y` is surjective. -/
theorem edgeResidue_surjective : Function.Surjective (edgeResidue N μ hμ hequiv hy) :=
  fun x => ⟨_, edgeResidue_explicitCup11_explicitInfl1 N μ hμ hequiv hy x⟩

/-- **The residue vanishes on inflated classes.** -/
@[simp]
theorem edgeResidue_explicitInfl2 (x : H2 (G ⧸ N) (FixedPoints.addSubgroup N P)) :
    edgeResidue N μ hμ hequiv hy (explicitInfl2 G P N x) = 0 := by
  rw [edgeResidue_eq_iff, hochschildSerreEdge_explicitInfl2, map_zero]

/-- **The kernel of the residue along `y`** consists of the classes inflated from `G ⧸ N`, for a
profinite group `G`. -/
theorem edgeResidue_eq_zero_iff [CompactSpace G] [TotallyDisconnectedSpace G] {z : H2 G P} :
    edgeResidue N μ hμ hequiv hy z = 0 ↔ z ∈ (explicitInfl2 G P N).range := by
  rw [edgeResidue_eq_iff, map_zero, hochschildSerreEdge_eq_zero_iff]

/-- **The residue depends only on the restriction of `y` to `N`.** -/
theorem edgeResidue_congr {y' : H1 G M}
    (hy' : Function.Bijective (resCupInvariants N μ hμ hequiv y'))
    (h : explicitRes1 G M N y = explicitRes1 G M N y') :
    edgeResidue N μ hμ hequiv hy = edgeResidue N μ hμ hequiv hy' := by
  refine DFunLike.ext _ _ fun z => ?_
  rw [edgeResidue_eq_iff, (edgeResidue_eq_iff N μ hμ hequiv hy').1 rfl]
  simp only [resCupInvariants_congr μ hμ hequiv h]

end TauCeti.ContCohomology
