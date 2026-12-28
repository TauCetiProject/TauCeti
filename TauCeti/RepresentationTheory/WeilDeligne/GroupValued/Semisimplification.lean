/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Representation.JordanDecomposition.Basic
public import TauCeti.RepresentationTheory.WeilDeligne.GroupValued.EssentiallyTempered
public import TauCeti.RepresentationTheory.WeilDeligne.GroupValued.IntegralWeight
public import TauCeti.RepresentationTheory.WeilDeligne.GroupValued.Isogeny
import TauCeti.Algebra.AlgebraicGroup.Representation.JordanDecomposition.Eigenvalue
import TauCeti.Algebra.AlgebraicGroup.Representation.JordanDecomposition.Naturality
import TauCeti.Algebra.Group.Hom.Powers

/-!
# Integral weights of lifts of the semisimplification of a parameter

Let `σ` be an `ℓ`-adic representation of the Weil group of a local field with values in an affine
group `G₁`, and let `(φ, N)` be a Weil–Deligne parameter whose homomorphism `φ` is the
semisimplification of `σ`. Then `σ` and `φ` are in general different homomorphisms, but the elements
`σ(w)` and `φ(w)` have conjugate semisimple parts for every `w`. This file shows that this is enough
to control the weights of a lift of `σ` through an isogeny `G₂ → G₁`.

Let `x` be a point of `G₂` whose image in `G₁` has semisimple part conjugate to that of `φ(w)`, over
an algebraically closed field of characteristic zero.

* If `(φ, N)` is pure, then on every representation of `G₂` the eigenvalues of `x` are Weil numbers
  of integer weight (`TauCeti.GroupWeilDeligneParameter.IsPure.isMixedPoint_of_isConj`).
* If `(φ, N)` is essentially tempered at an embedding `ι` into `ℂ`, and the Lie algebra of `G₁` has
  trivial center, then the eigenvalues of `x` have integral `ι`-weights
  (`TauCeti.GroupWeilDeligneParameter.IsEssentiallyTempered.exists_isIotaPure_intCast_of_isConj`).

If `x` lies over `φ(w)`, then the powers of `x` lift the restriction of `φ` to the powers of `w`,
and the statements are those for lifts of parameters; the first one then holds over every field of
characteristic zero. In general the semisimple part of `x` agrees with that of a point over `φ(w)`
up to conjugation and a nonzero power, because the kernel of the isogeny is finite. For lifts over a
finite extension of residue degree `n` the weights are relative to `q ^ n`, and `w` has degree
divisible by `n`.

## Main results

* `TauCeti.GroupWeilDeligneParameter.IsPure.isMixedPoint_of_isIsogeny`: the points of `G₂` over the
  values of a pure parameter are mixed.
* `TauCeti.GroupWeilDeligneParameter.IsPure.isMixedPoint_of_isConj`: the same for points with the
  semisimple part of a value, up to conjugation in `G₁`.
* `TauCeti.GroupWeilDeligneParameter.IsPure.isGeometricHom_of_isConj`: a homomorphism to `G₂` whose
  image in `G₁` has the semisimplification of a pure parameter is geometric.
* `TauCeti.GroupWeilDeligneParameter.IsEssentiallyTempered.exists_isIotaPure_intCast_of_isConj`: the
  version for essentially tempered parameters at a fixed `ι`.

## References

* D. Ciubotaru, M. Harris, *On the generalized Ramanujan and Arthur conjectures over function
  fields*, arXiv:2311.15300, §5, proof of Theorem 5.4.
-/

public section

open CategoryTheory Module WithConv TauCeti.HopfAlgebra

namespace TauCeti.GroupWeilDeligneParameter

universe u

variable {E : Type u} [Field E] {W : Type*} [Group W] [TopologicalSpace W]
  {H₁ H₂ : _root_.CommHopfAlgCat.{u} E} [Algebra.FiniteType E H₁] {deg : W →* Multiplicative ℤ}
  {q n : ℕ} {f : H₁ ⟶ H₂} {D : GroupWeilDeligneParameter E W H₁ deg q} {w : W}

omit [Algebra.FiniteType E H₁] in
/-- If the image of `x` under an isogeny and `t` have conjugate semisimple parts, then some point
`y` over `t` has the same semisimple part as `x` up to conjugation and a nonzero power. -/
private theorem exists_mapDomain_eq_and_isConj_pow [IsAlgClosed E]
    (hf : CommHopfAlgCat.IsIsogeny f) {x : WithConv (H₂ →ₐ[E] E)} {t : WithConv (H₁ →ₐ[E] E)}
    (h : IsConj (Point.semisimplePart E H₁ E (BialgHom.mapDomain f.hom x))
      (Point.semisimplePart E H₁ E t)) :
    ∃ y : WithConv (H₂ →ₐ[E] E), BialgHom.mapDomain f.hom y = t ∧ ∃ m : ℕ, m ≠ 0 ∧
      IsConj (Point.semisimplePart E H₂ E x ^ m) (Point.semisimplePart E H₂ E y ^ m) := by
  have hsurj : Function.Surjective (BialgHom.mapDomain (A := E) f.hom) :=
    hf.mapPointsFunctor_app_surjective E
  have := BialgHom.finite_ker_mapDomain (K := E) hf.finite
  obtain ⟨y, rfl⟩ := hsurj t
  exact ⟨y, rfl, Point.exists_isConj_semisimplePart_pow hsurj h⟩

section Pure

variable [Algebra ℚ E] [SeparatelyContinuousMul W] {Φ : W}

/-- **The points over the values of a pure parameter are mixed.** Let `(φ, N)` be a pure parameter
with values in `G₁` such that the elements of degree `0` have finite image, and suppose that there
is a geometric Frobenius lift. Let `w` have degree divisible by `n ≠ 0`, for instance an element of
the Weil group of an extension of residue degree `n`. For an isogeny `G₂ → G₁`, every point `y` of
`G₂` over `φ(w)` has on every representation of `G₂` only Weil `q ^ n`-numbers of integer weight as
eigenvalues. -/
theorem IsPure.isMixedPoint_of_isIsogeny (hD : D.IsPure) (hf : CommHopfAlgCat.IsIsogeny f)
    (hfin : (D.φ '' (deg.ker : Set W)).Finite) (hΦ : deg Φ = Multiplicative.ofAdd (-1))
    (hn : n ≠ 0) (hw : (n : ℤ) ∣ (deg w).toAdd) {y : WithConv (H₂ →ₐ[E] E)}
    (hy : BialgHom.mapDomain f.hom y = D.φ w) : IsMixedPoint ((q : ℝ) ^ n) y := by
  obtain ⟨d, hd⟩ := hw
  -- Replacing `(w, y)` by its inverse, we may assume that the degree of `w` is not positive.
  wlog hd0 : d ≤ 0 generalizing w y d with H
  · exact isMixedPoint_inv_iff.1 <|
      H (w := w⁻¹) (y := y⁻¹) (by rw [map_inv, hy, map_inv]) (-d) (by simp [hd]) (by omega)
  obtain ⟨m, rfl⟩ := Int.exists_eq_neg_ofNat hd0
  have hq : 1 < (q : ℝ) := by exact_mod_cast hD.one_lt hΦ
  rcases eq_or_ne m 0 with rfl | hm
  · -- A point over a value of finite order has finite order.
    have := BialgHom.finite_ker_mapDomain (K := E) hf.finite
    have hw1 : deg w = deg 1 := Multiplicative.toAdd.injective (by simpa using hd)
    obtain ⟨a, ha, hwa⟩ := D.φ.exists_pow_eq_pow_of_finite_image_ker deg hfin hw1
    obtain ⟨b, hb, hyb⟩ := MonoidHom.exists_pow_eq_pow_of_finite_image_ker (.id _)
      (BialgHom.mapDomain (A := E) f.hom) (Set.toFinite _) (x := y ^ a) (y := 1)
      (by rw [map_pow, hy, hwa, map_one, one_pow, map_one])
    exact isMixedPoint_of_pow_eq_one (one_lt_pow₀ hq hn) (mul_ne_zero ha hb)
      (by simpa [pow_mul] using hyb)
  · -- The powers of `y` lift the restriction of `φ` to the powers of `w`.
    refine IsMixedPoint.of_pow_left hm (by positivity) ?_
    rw [← pow_mul]
    have h := hD.isGeometricHom_of_isIsogeny_of_comp (deg' := zpowersHom _ (.ofAdd (-1)))
      (φ' := zpowersHom _ y) (ι := zpowersHom _ w) (Φ' := .ofAdd 1) hf hfin hΦ (mul_ne_zero hn hm)
      (fun k ↦ by simp [hd, mul_comm]) (by simp)
      (fun k ↦ by simp [hy, -BialgHom.mapDomain_apply])
    simpa using h.isMixedPoint (.ofAdd 1)

/-- **Purity up to semisimplification lifts through isogenies.** Let `(φ, N)` be a pure parameter
with values in `G₁` such that the elements of degree `0` have finite image, suppose that there is a
geometric Frobenius lift, and let `w` have degree divisible by `n ≠ 0`. Let `x` be a point of `G₂`
whose image under an isogeny `G₂ → G₁` has semisimple part conjugate to that of `φ(w)`. Then on
every representation of `G₂` the eigenvalues of `x` are Weil `q ^ n`-numbers of integer weight. -/
theorem IsPure.isMixedPoint_of_isConj [IsAlgClosed E] (hD : D.IsPure)
    (hf : CommHopfAlgCat.IsIsogeny f) (hfin : (D.φ '' (deg.ker : Set W)).Finite)
    (hΦ : deg Φ = Multiplicative.ofAdd (-1)) (hn : n ≠ 0) (hw : (n : ℤ) ∣ (deg w).toAdd)
    {x : WithConv (H₂ →ₐ[E] E)}
    (hconj : IsConj (Point.semisimplePart E H₁ E (BialgHom.mapDomain f.hom x))
      (Point.semisimplePart E H₁ E (D.φ w))) : IsMixedPoint ((q : ℝ) ^ n) x := by
  obtain ⟨y, hy, m, hm, hpow⟩ := exists_mapDomain_eq_and_isConj_pow hf hconj
  have hmix := hD.isMixedPoint_of_isIsogeny hf hfin hΦ hn hw hy
  obtain ⟨c, hc⟩ := isConj_iff.1 hpow
  have hq : (0 : ℝ) ≤ (q : ℝ) ^ n := by positivity
  rwa [← isMixedPoint_semisimplePart_iff, ← isMixedPoint_pow_iff hm hq,
    ← isMixedPoint_conj_iff (x := c), hc, isMixedPoint_pow_iff hm hq,
    isMixedPoint_semisimplePart_iff]

/-- **Lifts of the semisimplification of a pure parameter are geometric.** Let `(φ, N)` be a pure
parameter with values in `G₁` such that the elements of degree `0` have finite image, and suppose
that there is a geometric Frobenius lift. Let `j : W' → W` be a map whose values have degree
divisible by `n ≠ 0`, for instance the inclusion of the Weil group of an extension of residue degree
`n`. Let `G₂ → G₁` be an isogeny, and let `φ'` be a homomorphism from `W'` to the points of `G₂`
such that for every `w` the image of `φ'(w)` in `G₁` and `φ(j w)` have conjugate semisimple parts.
Then on every representation of `G₂` the eigenvalues of every `φ'(w)` are Weil `q ^ n`-numbers of
integer weight. -/
theorem IsPure.isGeometricHom_of_isConj [IsAlgClosed E] {W' : Type*} [Monoid W'] {j : W' → W}
    (hD : D.IsPure) (hf : CommHopfAlgCat.IsIsogeny f) (hfin : (D.φ '' (deg.ker : Set W)).Finite)
    (hΦ : deg Φ = Multiplicative.ofAdd (-1)) (hn : n ≠ 0)
    (hj : ∀ w, (n : ℤ) ∣ (deg (j w)).toAdd) {φ' : W' →* WithConv (H₂ →ₐ[E] E)}
    (hconj : ∀ w, IsConj (Point.semisimplePart E H₁ E (BialgHom.mapDomain f.hom (φ' w)))
      (Point.semisimplePart E H₁ E (D.φ (j w)))) :
    IsGeometricHom φ' ((q : ℝ) ^ n) :=
  isGeometricHom_iff.2 fun w ↦ hD.isMixedPoint_of_isConj hf hfin hΦ hn (hj w) (hconj w)

end Pure

section EssentiallyTempered

attribute [local instance] Derivation.adjointComodule

/-- **Integral `ι`-weights up to semisimplification lift through isogenies.** Let `(φ, N)` be a
parameter with values in `G₁` that is essentially tempered at `ι`, suppose that the Lie algebra of
`G₁` has trivial center, and let `w` have degree divisible by `n`. Let `x` be a point of `G₂` whose
image under an isogeny `G₂ → G₁` has semisimple part conjugate to that of `φ(w)`. Then on every
representation of `G₂` the eigenvalues of `x` have integral `ι`-weights relative to `q ^ n`. -/
theorem IsEssentiallyTempered.exists_isIotaPure_intCast_of_isConj [IsAlgClosed E] {ι : E →+* ℂ}
    (hD : D.IsEssentiallyTempered ι)
    (hZ : LieAlgebra.center E (Dual E (Bialgebra.CotangentSpace E H₁)) = ⊥)
    (hf : CommHopfAlgCat.IsIsogeny f) (hw : (n : ℤ) ∣ (deg w).toAdd) {x : WithConv (H₂ →ₐ[E] E)}
    (hconj : IsConj (Point.semisimplePart E H₁ E (BialgHom.mapDomain f.hom x))
      (Point.semisimplePart E H₁ E (D.φ w))) {M : Type u} [AddCommGroup M] [Module E M]
    [Comodule E H₂ M] {α : E}
    (hα : End.HasEigenvalue (Comodule.basePointsRepresentation (H := H₂) M x) α) :
    ∃ i : ℤ, IsIotaPure ι ((q : ℝ) ^ n) i α := by
  obtain ⟨d, hd⟩ := hw
  obtain ⟨y, hy, m, hm, hpow⟩ := exists_mapDomain_eq_and_isConj_pow hf hconj
  -- Some eigenvalue `β` of `y` has the same `m`-th power as `α`.
  obtain ⟨β, hβ, hβy⟩ := exists_hasEigenvalue_pow_eq_of_isConj_semisimplePart_pow hm hpow hα
  -- The powers of `y` lift the restriction of `φ` to the powers of `w`.
  obtain ⟨i, hi⟩ := hD.exists_isIotaPure_intCast_of_isIsogeny hZ hf (n := n) (M := M) (α := β)
    (deg' := zpowersHom _ (.ofAdd d)) (φ' := zpowersHom _ y) (j := zpowersHom _ w)
    (fun k ↦ by simp [hd, mul_left_comm]) (fun k ↦ by simp [hy, -BialgHom.mapDomain_apply])
    (w := .ofAdd 1) (by simpa using hβy)
  exact ⟨i, (isIotaPure_pow_pow_iff hm).1 (hβ ▸ (isIotaPure_pow_pow_iff hm).2 hi)⟩

end EssentiallyTempered

end TauCeti.GroupWeilDeligneParameter
