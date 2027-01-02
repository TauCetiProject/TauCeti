/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.Tower
public import TauCeti.RepresentationTheory.Homological.ContCohomology.ExplicitFunctoriality

/-!
# Second cohomology of an inverse limit is detected on the levels

Let `M` be the inverse limit of a tower `⋯ → N 1 → N 0` of topological modules over a topological
monoid `G`. If `lim¹` of the tower of continuous `1`-cocycles `Z¹(G, N n)` is trivial, a class in
the explicit continuous cohomology `H²(G, M)` is determined by its images in the groups
`H²(G, N n)`. The reason is that primitives of a `2`-cocycle at successive levels differ by
`1`-cocycles, and the vanishing of `lim¹` corrects them to a compatible sequence.

The condition holds if the maps `Z¹(G, N (n + 1)) → Z¹(G, N n)` are surjective
(`TauCeti.GroupTower.subsingleton_limOne_of_surjective`), and also if `H¹(G, N n) = 0` for each `n`
and `lim¹` of the modules `N n` is trivial.

For towers of discrete coefficient modules with surjective transitions and jointly continuous group
actions, and the cohomology of homogeneous continuous cochains,
`TauCeti.ContinuousCohomology.milnorShortComplex_shortExact` gives the complete sequence
`0 → lim¹ Hⁿ → Hⁿ⁺¹(lim) → lim Hⁿ⁺¹ → 0`. Here the modules `N n` are not assumed discrete, the
transitions are not assumed surjective, and the cocycles are explicit.

## Main definitions

* `TauCeti.ContCohomology.cocycleTower`: the tower of the groups `Z¹(G, N n)`, written
  multiplicatively.

## Main results

* `TauCeti.ContCohomology.subsingleton_limOne_cocycleTower`: `lim¹` of the groups `Z¹(G, N n)` is
  trivial if `lim¹` of the modules `N n` and the groups `H¹(G, N n)` are.
* `TauCeti.ContCohomology.H2.eq_zero_of_forall_explicitCoeff2_eq_zero`: a class in `H²(G, M)` that
  vanishes in every `H²(G, N n)` is zero.
* `TauCeti.ContCohomology.H2.eq_of_forall_explicitCoeff2_eq`: two classes in `H²(G, M)` with the
  same image in every `H²(G, N n)` are equal.

## References

* K. Rubin, *Euler Systems*, Appendix B, §2.
-/

public section

open Topology

namespace TauCeti.ContCohomology

variable {G : Type*} [Monoid G] [TopologicalSpace G]
  {N : ℕ → Type*} [∀ n, AddCommGroup (N n)] [∀ n, TopologicalSpace (N n)]
  [∀ n, IsTopologicalAddGroup (N n)] [∀ n, DistribMulAction G (N n)]
  (q : ∀ n, N (n + 1) →+[G] N n) (hq : ∀ n, Continuous (q n))

/-- The tower of the groups `Z¹(G, N n)` of continuous `1`-cocycles in a tower of topological
`G`-modules, written multiplicatively. -/
def cocycleTower : GroupTower fun n ↦ Multiplicative (Z1 G (N n)) := fun n ↦
  (cocyclesMap1 G (N (n + 1)) G (N n) (ContinuousMonoidHom.id G) (q n) (hq n)
    fun g m ↦ (q n).map_smul g m).toMultiplicative

/-- The transition maps of `cocycleTower` apply the maps `q n` to the values of a cocycle. -/
@[simp]
theorem cocycleTower_apply (n : ℕ) (c : Multiplicative (Z1 G (N (n + 1)))) (g : G) :
    ((cocycleTower q hq n c).toAdd : G → N n) g = q n ((c.toAdd : G → N (n + 1)) g) :=
  cocyclesMap1_apply _ _ _ _ _ _ _ _ _ g

/-- If `H¹(G, N n) = 0` for each `n` and `lim¹` of the modules `N n` is trivial, then `lim¹` of the
groups `Z¹(G, N n)` is trivial, because each cocycle is the coboundary of an element of `N n`. -/
theorem subsingleton_limOne_cocycleTower [∀ n, ContinuousSMul G (N n)]
    [∀ n, Subsingleton (H1 G (N n))]
    (h : Subsingleton (GroupTower.limOne (G := fun n ↦ Multiplicative (N n))
      fun n ↦ (q n : N (n + 1) →+ N n).toMultiplicative)) :
    Subsingleton (cocycleTower q hq).limOne := by
  -- the differential `d⁰` is a morphism of towers from the modules to the cocycles
  let d : GroupTower.Hom (G := fun n ↦ Multiplicative (N n))
      (fun n ↦ (q n : N (n + 1) →+ N n).toMultiplicative) (cocycleTower q hq) :=
    { app n := ((d0 G (N n)).codRestrict (Z1 G (N n)) fun t ↦
        B1_le_Z1 G (N n) (d0_mem_B1 t)).toMultiplicative
      comm n t := Multiplicative.toAdd.injective <| Subtype.ext <| funext fun g ↦
        (cocycleTower_apply q hq n _ g).trans
          (map_d0_apply (q n : N (n + 1) →+ N n) (q n).map_smul t.toAdd g) }
  -- it is surjective on each level, hence on `lim¹`
  refine Function.Surjective.subsingleton (f := d.limOneMap) fun x ↦ ?_
  induction x using Quotient.inductionOn with | _ x
  have hd n : ∃ t, d.app n t = x.val n := by
    obtain ⟨t, ht⟩ := AddMonoidHom.mem_range.1 <| (range_d0 G (N n)).symm ▸
      H1pi_eq_zero_iff.1 (Subsingleton.elim (H1pi G (N n) (x.val n).toAdd) 0)
    exact ⟨.ofAdd t, Multiplicative.toAdd.injective (Subtype.ext ht)⟩
  choose t ht using hd
  exact ⟨Quotient.mk'' ⟨t⟩, (d.limOneMap_mk _).trans <|
    congrArg Quotient.mk'' <|
      GroupTower.Twisted.ext (funext fun n ↦ (d.val_twistedMap _ n).trans (ht n))⟩

variable [ContinuousMul G] [∀ n, ContinuousSMul G (N n)]
  {M : Type*} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [DistribMulAction G M] [ContinuousSMul G M] (p : ∀ n, M →+[G] N n)

/-- **The second cohomology of an inverse limit is detected on the levels.** Let `M` be the inverse
limit of a tower `N n` of topological `G`-modules: `M` embeds into the product by the maps `p n`,
and each compatible sequence comes from `M`. If `lim¹` of the groups `Z¹(G, N n)` is trivial, a
class in `H²(G, M)` is zero when its images in all `H²(G, N n)` are. -/
theorem H2.eq_zero_of_forall_explicitCoeff2_eq_zero
    (hZ : Subsingleton (cocycleTower q hq).limOne) (hp : IsEmbedding fun m n ↦ p n m)
    (hqp : ∀ n m, q n (p (n + 1) m) = p n m)
    (hlim : ∀ x : ∀ n, N n, (∀ n, q n (x (n + 1)) = x n) → ∃ m, ∀ n, p n m = x n) {c : H2 G M}
    (h : ∀ n, explicitCoeff2 G M (p n) ((continuous_apply n).comp hp.continuous) c = 0) :
    c = 0 := by
  induction c using QuotientAddGroup.induction_on with | H z
  -- a primitive `x n` of the image of the cocycle `z` at each level
  have h1 n : ∃ x : G → N n, Continuous x ∧
      d1 G (N n) x = fun a ↦ p n ((z : G × G → M) a) := by
    obtain ⟨x, hxc, hx⟩ := mem_B2_iff.1
      (H2pi_eq_zero_iff.1 ((explicitCoeff2_mk G M (p n) _ z).symm.trans (h n)))
    exact ⟨x, hxc, hx.trans (funext fun a ↦ cocyclesMap2_apply _ _ _ _ _ _ _ _ z a.1 a.2)⟩
  choose x hxc hx using h1
  -- successive primitives differ by a cocycle
  have h2 n : (x n - fun g ↦ q n (x (n + 1) g)) ∈ Z1 G (N n) := by
    refine mem_Z1_iff.2 ⟨(hxc n).sub ((hq n).comp (hxc (n + 1))), d1_apply_eq_zero_iff.1 ?_⟩
    rw [map_sub, hx, sub_eq_zero]
    ext ⟨g, k⟩
    exact ((map_d1_apply (q n : N (n + 1) →+ N n) (q n).map_smul (x (n + 1)) g k).symm.trans
      ((congrArg (q n) (congrFun (hx (n + 1)) (g, k))).trans (hqp n _))).symm
  -- as `lim¹` is trivial, cocycles `m n` correct the primitives to a compatible sequence
  obtain ⟨m, hm⟩ := (GroupTower.limOne_mk_eq_mk_iff (cocycleTower q hq)
    (x := fun n ↦ Multiplicative.ofAdd ⟨_, h2 n⟩) (y := 1)).1 (hZ.elim _ _)
  let y n : G → N n := x n - ((m n).toAdd : G → N n)
  have hm0 n := mem_Z1_iff.1 (Subtype.property (m n).toAdd)
  have hdy n : d1 G (N n) (y n) = fun a ↦ p n ((z : G × G → M) a) := by
    rw [map_sub, hx, d1_apply_eq_zero_iff.2 (hm0 n).2, sub_zero]
  have hy n g : q n (y (n + 1) g) = y n g := by
    have h3 := congrFun (congrArg Subtype.val (congrArg Multiplicative.toAdd (hm n))) g
    simp only [Pi.one_apply, mul_one, toAdd_mul, toAdd_inv, toAdd_ofAdd, AddSubgroup.coe_add,
      AddSubgroup.coe_neg, Pi.add_apply, Pi.neg_apply, Pi.sub_apply, cocycleTower_apply] at h3
    simp only [y, Pi.sub_apply]
    rw [map_sub, ← sub_eq_zero, ← sub_eq_zero.2 h3]
    abel
  choose f hf using fun g ↦ hlim (fun n ↦ y n g) fun n ↦ hy n g
  refine H2pi_eq_zero_iff.2 (mem_B2_iff.2 ⟨f, ?_, funext fun a ↦ hp.injective (funext fun n ↦ ?_)⟩)
  · exact hp.isInducing.continuous_iff.2 <| continuous_pi fun n ↦
      ((hxc n).sub (hm0 n).1).congr fun g ↦ (hf g n).symm
  · refine (map_d1_apply (p n : M →+ N n) (p n).map_smul f a.1 a.2).trans ?_
    exact (congrArg (fun c ↦ d1 G (N n) c a) (funext fun g ↦ hf g n)).trans (congrFun (hdy n) a)

/-- **A class in the second cohomology of an inverse limit is determined by its images.** Let `M` be
the inverse limit of a tower `N n` of topological `G`-modules: `M` embeds into the product by the
maps `p n`, and each compatible sequence comes from `M`. If `lim¹` of the groups `Z¹(G, N n)` is
trivial, two classes in `H²(G, M)` with the same image in every `H²(G, N n)` are equal. -/
theorem H2.eq_of_forall_explicitCoeff2_eq
    (hZ : Subsingleton (cocycleTower q hq).limOne) (hp : IsEmbedding fun m n ↦ p n m)
    (hqp : ∀ n m, q n (p (n + 1) m) = p n m)
    (hlim : ∀ x : ∀ n, N n, (∀ n, q n (x (n + 1)) = x n) → ∃ m, ∀ n, p n m = x n) {c c' : H2 G M}
    (h : ∀ n, explicitCoeff2 G M (p n) ((continuous_apply n).comp hp.continuous) c =
      explicitCoeff2 G M (p n) ((continuous_apply n).comp hp.continuous) c') :
    c = c' :=
  sub_eq_zero.1 <| H2.eq_zero_of_forall_explicitCoeff2_eq_zero q hq p hZ hp hqp hlim fun n ↦ by
    rw [map_sub, h, sub_self]

end TauCeti.ContCohomology
