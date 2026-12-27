/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Nonabelian.CentralRestriction
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Nonabelian.Twist

/-!
# The fibres of the restriction of classes with a central restriction

Let `N` be a normal subgroup of a topological group `W` that acts trivially on the `W`-group `A`,
and let `Z` be a central subgroup of `A`. The sequence

`1 → H¹(W ⧸ N, A) → H¹(N → W, Z → A) → Hom_W(N, Z)`

is exact, so it describes the fibre of the restriction over the trivial homomorphism. This file
describes each fibre by twisting. Let `c : W → A` be a cocycle with values in `Z` on `N`. As `Z` is
central, `N` acts trivially on the twist `₍c₎A`. The classes in `H¹(N → W, Z → A)` with the same
restriction to `N` as `c` are in bijection with `H¹(W ⧸ N, ₍c₎A)`.

So `H¹(N → W, Z → A)` is finite if `Hom_W(N, Z)` and the sets `H¹(W ⧸ N, ₍c₎A)` are finite. Kaletha
uses this argument to show that his cohomology set for rigid inner twists of an affine algebraic
group over a local field of characteristic zero is finite.

## Main definitions

* `TauCeti.NonabelianH1.restrictHomFiberEquiv`: the bijection of `H¹(W ⧸ N, ₍c₎A)` with the fibre of
  the restriction through the class of `c`.

## Main results

* `TauCeti.NonabelianH1.Twist.smul_eq_self_of_mem_center`: `g` acts trivially on `₍c₎A` if it acts
  trivially on `A` and `c g` is central.
* `TauCeti.NonabelianH1.restrictHom_eq_restrictHom_mk_iff`: two classes have the same restriction
  exactly when they differ by an inflated class of the twist.
* `TauCeti.NonabelianH1.finite_centralRestriction`: the finiteness of `H¹(N → W, Z → A)`.

## References

* T. Kaletha, *Rigid inner forms of real and p-adic groups*, Ann. of Math. 184 (2016), Fact 3.4.
* J.-P. Serre, *Galois Cohomology*, Springer, 1997, I.5.4.
-/

public section

namespace TauCeti.NonabelianH1

variable {W A : Type*} [Group W] [TopologicalSpace W] [Group A] [TopologicalSpace A]
  [MulDistribMulAction W A]

/-- An element `g` that acts trivially on `A` acts trivially on the twist `₍c₎A` if `c g` is
central. -/
theorem Twist.smul_eq_self_of_mem_center {c : Cocycle W A} {g : W} (hg : ∀ a : A, g • a = a)
    (hc : c g ∈ Subgroup.center A) (x : Twist c) : g • x = x := by
  rw [Twist.smul_eq_self_iff, hg]
  exact (Subgroup.mem_center_iff.1 hc _).symm

variable [IsTopologicalGroup A] {N : Subgroup W} [N.Normal] {Z : Subgroup A}
  (hN : ∀ n ∈ N, ∀ a : A, n • a = a) (hZ : Z ≤ Subgroup.center A) {c : Cocycle W A}
  (hc : ∀ n ∈ N, c n ∈ Z)

include hc in
/-- The twist by `c` of an inflated class is in `H¹(N → W, Z → A)`, if `c` has values in `Z`
on `N`. -/
theorem ofTwistEquiv_infl_mem_centralRestriction
    (d : NonabelianH1 (W ⧸ N) (FixedPoints.subgroup N (Twist c))) :
    ofTwistEquiv c (infl N d) ∈ centralRestriction N Z := by
  induction d using induction_on with | mk d =>
  rw [infl_mk, ofTwistEquiv_mk]
  refine mem_centralRestriction_iff.2 ⟨_, fun n hn ↦ ?_, rfl⟩
  rw [Cocycle.ofTwistEquiv_apply, Cocycle.map_quotientMk_apply_of_mem d hn, Twist.toOriginal_one,
    one_mul]
  exact hc n hn

include hZ in
/-- A class in `H¹(N → W, Z → A)` has the same restriction to `N` as the cocycle `c` exactly when it
is the twist by `c` of a class inflated from `W ⧸ N`. -/
theorem restrictHom_eq_restrictHom_mk_iff
    (x : (centralRestriction N Z : Set (NonabelianH1 W A))) :
    restrictHom hN x = restrictHom (Z := Z) hN
        ⟨mk c, mem_centralRestriction_iff.2 ⟨c, hc, rfl⟩⟩ ↔
      (ofTwistEquiv c).symm x ∈ Set.range (infl N) := by
  obtain ⟨x, hx⟩ := x
  induction x using induction_on with | mk f =>
  rw [← centralRestriction_bot, ofTwistEquiv_symm_mk, mk_mem_centralRestriction_iff
    (fun n hn ↦ Twist.smul_eq_self_of_mem_center (hN n hn) (hZ (hc n hn))) bot_le,
    ContinuousMonoidHom.ext_iff, Subtype.forall]
  refine forall₂_congr fun n hn ↦ ?_
  rw [Subtype.ext_iff, coe_restrictHom_mk_apply hN hZ, coe_restrictHom_mk_apply hN hZ,
    Subgroup.mem_bot, Twist.ext_iff, Cocycle.toOriginal_ofTwistEquiv_symm_apply,
    Twist.toOriginal_one, mul_inv_eq_one]

/-- **The fibres of the restriction to `N`.** The classes in `H¹(N → W, Z → A)` with the same
restriction to `N` as the cocycle `c` are in bijection with `H¹(W ⧸ N, (₍c₎A)ᴺ)`, by inflation and
twisting by `c`. Here `N` acts trivially on `₍c₎A`, by
`TauCeti.NonabelianH1.Twist.smul_eq_self_of_mem_center`. -/
noncomputable def restrictHomFiberEquiv :
    NonabelianH1 (W ⧸ N) (FixedPoints.subgroup N (Twist c)) ≃
      {x : (centralRestriction N Z : Set (NonabelianH1 W A)) //
        restrictHom hN x = restrictHom (Z := Z) hN
          ⟨mk c, mem_centralRestriction_iff.2 ⟨c, hc, rfl⟩⟩} :=
  .ofBijective
    (fun d ↦ ⟨⟨ofTwistEquiv c (infl N d), ofTwistEquiv_infl_mem_centralRestriction hc d⟩,
      (restrictHom_eq_restrictHom_mk_iff hN hZ hc _).2 <|
        Set.mem_range.2 ⟨d, ((ofTwistEquiv c).symm_apply_apply _).symm⟩⟩)
    ⟨fun d d' h ↦ infl_injective N <| (ofTwistEquiv c).injective <|
      congrArg (fun y ↦ (y.val : NonabelianH1 W A)) h, fun ⟨x, hx⟩ ↦ by
      obtain ⟨d, hd⟩ := (restrictHom_eq_restrictHom_mk_iff hN hZ hc x).1 hx
      exact ⟨d, Subtype.ext <| Subtype.ext <|
        (congrArg (ofTwistEquiv c) hd).trans ((ofTwistEquiv c).apply_symm_apply _)⟩⟩

/-- The bijection with the fibre is inflation followed by twisting. -/
@[simp]
theorem coe_restrictHomFiberEquiv_apply
    (d : NonabelianH1 (W ⧸ N) (FixedPoints.subgroup N (Twist c))) :
    ((restrictHomFiberEquiv hN hZ hc d).val : NonabelianH1 W A) = ofTwistEquiv c (infl N d) :=
  (rfl)

include hN hZ in
/-- **Finiteness of `H¹(N → W, Z → A)`.** Let `N` act trivially on `A`, and let `Z` be central. If
there are finitely many `W`-equivariant continuous homomorphisms `N → Z`, and if `H¹(W ⧸ N, ₍c₎A)`
is finite for each cocycle `c` with values in `Z` on `N`, then `H¹(N → W, Z → A)` is finite. -/
theorem finite_centralRestriction
    (hfin : {φ : N →ₜ* Z | ∀ (w : W) (n : N),
      (φ ⟨w * n * w⁻¹, ‹N.Normal›.conj_mem n n.property w⟩ : A) = w • (φ n : A)}.Finite)
    (h : ∀ c : Cocycle W A, (∀ n ∈ N, c n ∈ Z) →
      Finite (NonabelianH1 (W ⧸ N) (FixedPoints.subgroup N (Twist c)))) :
    (centralRestriction N Z : Set (NonabelianH1 W A)).Finite := by
  let r (x : (centralRestriction N Z : Set (NonabelianH1 W A))) :
      {φ : N →ₜ* Z | ∀ (w : W) (n : N),
        (φ ⟨w * n * w⁻¹, ‹N.Normal›.conj_mem n n.property w⟩ : A) = w • (φ n : A)} :=
    ⟨restrictHom hN x, restrictHom_conj hN hZ x⟩
  have := hfin.to_subtype
  have hr : ∀ φ, Finite {x // r x = φ} := by
    intro φ
    by_cases hφ : ∃ x, r x = φ
    · obtain ⟨⟨x, hx⟩, rfl⟩ := hφ
      obtain ⟨c, hc, rfl⟩ := mem_centralRestriction_iff.1 hx
      have := h c hc
      exact Finite.of_equiv _ <| (restrictHomFiberEquiv hN hZ hc).trans <|
        Equiv.subtypeEquivRight fun x ↦
          ⟨fun h ↦ Subtype.ext h, congrArg Subtype.val⟩
    · exact @Finite.of_subsingleton _ ⟨fun x ↦ (hφ ⟨x, x.property⟩).elim⟩
  exact Set.finite_coe_iff.1 (Finite.of_equiv _ (Equiv.sigmaFiberEquiv r))

end TauCeti.NonabelianH1
