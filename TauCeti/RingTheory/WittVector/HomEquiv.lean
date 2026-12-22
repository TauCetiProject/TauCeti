/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.WittVector.MapEquiv
public import TauCeti.RingTheory.WittVector.PadicConstants
import TauCeti.RingTheory.WittVector.AdicLift

/-!
# Homomorphisms between rings of Witt vectors

Let `k` be a perfect ring of characteristic `p` and `R` any commutative ring of characteristic `p`.
Every ring homomorphism `𝕎 k →+* 𝕎 R` is `WittVector.map g` for exactly one ring homomorphism
`g : k →+* R`, its reduction on `0`-th Witt coordinates (`WittVector.mapHomEquiv`). In particular
`𝕎` is fully faithful on perfect rings of characteristic `p`.

Every ring homomorphism `𝕎 k →+* 𝕎 R` is a map over `ℤ_p`, so the same statement holds for
`ℤ_p`-algebra homomorphisms (`WittVector.mapAlgHomEquiv`), and it is multiplicative on
endomorphisms and on automorphisms (`WittVector.mapEndEquiv`, `WittVector.mapAutEquiv`). The
Witt-vector Frobenius corresponds to `a ↦ a ^ p` (`WittVector.mapHomEquiv_symm_frobenius`). That it
is the only lift of `a ↦ a ^ p` is also `TauCeti.WittVector.eq_frobenius_of_isFrobeniusLift`, stated
there by congruence modulo `p`.

The proof uses that `𝕎 R` is separated for the kernel `V(𝕎 R)` of the `0`-th coordinate, whose
`(n + 1)`-st power lies in `(p ^ n)` as `V x * V y = p * V (x * y)`. A ring homomorphism from `𝕎 k`
to a ring separated for an ideal containing `p` is determined by its reduction modulo that ideal
(`TauCeti.WittVector.eq_of_mk_comp_eq`).

## Main definitions

* `WittVector.mapHomEquiv p k R`: the bijection `(k →+* R) ≃ (𝕎 k →+* 𝕎 R)`, `g ↦ 𝕎(g)`.
* `WittVector.mapAlgHomEquiv p k R`: the bijection
  `(k →ₐ[ZMod p] R) ≃ (𝕎 k →ₐ[ℤ_[p]] 𝕎 R)`.
* `WittVector.mapEndEquiv p k`, `WittVector.mapAutEquiv p k`: the resulting isomorphisms of
  endomorphism monoids and of automorphism groups.

## Main results

* `WittVector.ringHom_ext_coeff_zero`: a ring homomorphism `𝕎 k →+* 𝕎 R` is determined by the
  `0`-th coordinates of its values.
* `WittVector.mapHomEquiv_symm_frobenius`: the Witt-vector Frobenius reduces to `a ↦ a ^ p`.

## References

* J.-P. Serre, *Local Fields*, Graduate Texts in Mathematics 67, Springer (1979), Chapter II,
  §5, Proposition 10, and §6, for `R` perfect.
-/

public section

noncomputable section

namespace WittVector

variable {p : ℕ} [Fact p.Prime]

local notation "𝕎" => WittVector p

section Separated

variable {R : Type*} [CommRing R]

/-- The `(n + 1)`-st power of the ideal `V(𝕎 R)` of Witt vectors with vanishing `0`-th coordinate is
contained in `(p ^ n)`. -/
theorem ker_constantCoeff_pow_succ_le (n : ℕ) :
    RingHom.ker (constantCoeff : 𝕎 R →+* R) ^ (n + 1) ≤ Ideal.span {(p : 𝕎 R) ^ n} := by
  set I := RingHom.ker (constantCoeff : 𝕎 R →+* R)
  have hV {x : 𝕎 R} (hx : x ∈ I) : ∃ y, verschiebung y = x :=
    ⟨_, (eq_iterate_verschiebung (n := 1) fun i hi ↦ by
      rwa [Nat.lt_one_iff.mp hi, ← constantCoeff_apply, ← RingHom.mem_ker]).symm⟩
  have hI : I * I ≤ Ideal.span {(p : 𝕎 R)} * I := by
    refine Ideal.mul_le.mpr fun x hx y hy ↦ ?_
    obtain ⟨a, rfl⟩ := hV hx
    obtain ⟨b, rfl⟩ := hV hy
    rw [verschiebung_mul_verschiebung]
    exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _)
      (RingHom.mem_ker.mpr <| by rw [constantCoeff_apply, verschiebung_coeff_zero])
  have hpow : I ^ (n + 1) ≤ Ideal.span {(p : 𝕎 R)} ^ n * I := by
    induction n with
    | zero => simp
    | succ n ih =>
      calc I ^ (n + 1 + 1) ≤ Ideal.span {(p : 𝕎 R)} ^ n * I * I := by
            rw [pow_succ]; exact Ideal.mul_mono_left ih
        _ ≤ Ideal.span {(p : 𝕎 R)} ^ (n + 1) * I := by
            rw [mul_assoc, pow_succ, mul_assoc]; exact Ideal.mul_mono_right hI
  exact hpow.trans (Ideal.mul_le_left.trans (Ideal.span_singleton_pow _ _).le)

variable (p R) in
/-- In characteristic `p`, the `0`-th coordinate of `p : 𝕎 R` vanishes. -/
theorem natCast_mem_ker_constantCoeff [CharP R p] :
    (p : 𝕎 R) ∈ RingHom.ker (constantCoeff : 𝕎 R →+* R) := by
  rw [RingHom.mem_ker, map_natCast, CharP.cast_eq_zero]

/-- In characteristic `p`, `𝕎 R` is separated for the ideal of Witt vectors with vanishing `0`-th
coordinate. For `R` perfect this ideal is `(p)`. -/
instance isHausdorff_ker_constantCoeff [CharP R p] :
    IsHausdorff (RingHom.ker (constantCoeff : 𝕎 R →+* R)) (𝕎 R) where
  haus' x hx := by
    refine IsHausdorff.haus (I := Ideal.span {(p : 𝕎 R)}) inferInstance x fun n ↦ ?_
    have h := hx (n + 1)
    rw [SModEq.zero, smul_eq_mul, Ideal.mul_top] at h ⊢
    rw [Ideal.span_singleton_pow]
    exact ker_constantCoeff_pow_succ_le n h

end Separated

section Hom

variable (p) (k R : Type*) [CommRing k] [CharP k p] [PerfectRing k p] [CommRing R] [CharP R p]

variable {p k R} in
/-- **A ring homomorphism `𝕎 k →+* 𝕎 R` is determined by the `0`-th coordinates of its values**, for
`k` perfect of characteristic `p` and `R` of characteristic `p`. -/
theorem ringHom_ext_coeff_zero {f g : 𝕎 k →+* 𝕎 R} (h : ∀ x, (f x).coeff 0 = (g x).coeff 0) :
    f = g :=
  TauCeti.WittVector.eq_of_mk_comp_eq (natCast_mem_ker_constantCoeff p R) <| RingHom.ext fun x ↦
    Ideal.Quotient.eq.mpr <| by
      rw [RingHom.mem_ker, map_sub, constantCoeff_apply, constantCoeff_apply, h, sub_self]

/-- **`𝕎` is fully faithful on perfect rings.** For `k` a perfect ring of characteristic `p` and `R`
a ring of characteristic `p`, `g ↦ WittVector.map g` is a bijection from ring homomorphisms
`k →+* R` to ring homomorphisms `𝕎 k →+* 𝕎 R`. Its inverse is reduction on `0`-th coordinates
(`WittVector.mapHomEquiv_symm_coeff_zero`). -/
def mapHomEquiv : (k →+* R) ≃ (𝕎 k →+* 𝕎 R) where
  toFun := map
  invFun f := (RingHom.quotientKerEquivOfSurjective (constantCoeff_surjective p)).toRingHom.comp
    (TauCeti.WittVector.residueHom (natCast_mem_ker_constantCoeff p R) f)
  left_inv g := RingHom.ext fun x ↦ by simp [map_teichmuller]
  right_inv f := ringHom_ext_coeff_zero fun x ↦ by
    have h := congr(RingHom.quotientKerEquivOfSurjective (constantCoeff_surjective p)
      ($(TauCeti.WittVector.residueHom_comp_constantCoeff
        (natCast_mem_ker_constantCoeff p R) f) x))
    simpa [map_coeff] using h

@[simp]
theorem mapHomEquiv_apply (g : k →+* R) : mapHomEquiv p k R g = map g := (rfl)

variable {p k R} in
/-- The reduction of `f : 𝕎 k →+* 𝕎 R`, on the `0`-th coordinate of a Witt vector. -/
@[simp]
theorem mapHomEquiv_symm_coeff_zero (f : 𝕎 k →+* 𝕎 R) (x : 𝕎 k) :
    (mapHomEquiv p k R).symm f (x.coeff 0) = (f x).coeff 0 := by
  conv_rhs => rw [← (mapHomEquiv p k R).apply_symm_apply f, mapHomEquiv_apply, map_coeff]

variable {p k R} in
/-- The reduction of `f : 𝕎 k →+* 𝕎 R` sends `a` to the `0`-th coordinate of `f [a]`. -/
theorem mapHomEquiv_symm_apply (f : 𝕎 k →+* 𝕎 R) (a : k) :
    (mapHomEquiv p k R).symm f a = (f (teichmuller p a)).coeff 0 := by
  rw [← mapHomEquiv_symm_coeff_zero, teichmuller_coeff_zero]

/-- The Witt-vector Frobenius of `𝕎 k` reduces to the Frobenius `a ↦ a ^ p` of `k`. As `mapHomEquiv`
is a bijection, it is the only ring endomorphism of `𝕎 k` that does. -/
@[simp]
theorem mapHomEquiv_symm_frobenius :
    (mapHomEquiv p k k).symm frobenius = _root_.frobenius k p := by
  rw [Equiv.symm_apply_eq, mapHomEquiv_apply, frobenius_eq_map_frobenius]

end Hom

section AlgHom

variable (p) (k R : Type*) [CommRing k] [CharP k p] [PerfectRing k p] [CommRing R] [CharP R p]
  [Algebra (ZMod p) k] [Algebra (ZMod p) R] [Algebra ℤ_[p] (WittVector p k)]
  [Algebra ℤ_[p] (WittVector p R)]

/-- For `k` a perfect ring of characteristic `p` and `R` a ring of characteristic `p`,
`g ↦ WittVector.map g` is a bijection from `𝔽_p`-algebra homomorphisms `k → R` to `ℤ_p`-algebra
homomorphisms `𝕎 k → 𝕎 R`. -/
def mapAlgHomEquiv : (k →ₐ[ZMod p] R) ≃ (𝕎 k →ₐ[ℤ_[p]] 𝕎 R) where
  toFun g := (g : k →+* R).wittVectorMapAlgHom fun r ↦ by simp
  invFun f :=
    { (mapHomEquiv p k R).symm f with
      commutes' := fun a ↦ RingHom.congr_fun (Subsingleton.elim
        (((mapHomEquiv p k R).symm (f : 𝕎 k →+* 𝕎 R)).comp (algebraMap (ZMod p) k))
        (algebraMap (ZMod p) R)) a }
  left_inv g := AlgHom.toRingHom_injective <|
    (mapHomEquiv p k R).symm_apply_eq.mpr <| RingHom.ext fun x ↦ by simp
  right_inv f := AlgHom.ext fun x ↦ (RingHom.wittVectorMapAlgHom_apply _ _ x).trans
    congr($((mapHomEquiv p k R).apply_symm_apply (f : 𝕎 k →+* 𝕎 R)) x)

variable {p k R}

@[simp]
theorem mapAlgHomEquiv_apply (g : k →ₐ[ZMod p] R) (x : 𝕎 k) :
    mapAlgHomEquiv p k R g x = map (g : k →+* R) x :=
  RingHom.wittVectorMapAlgHom_apply ..

/-- The reduction of a `ℤ_p`-algebra homomorphism `𝕎 k → 𝕎 R`, on the `0`-th coordinate of a Witt
vector. -/
@[simp]
theorem mapAlgHomEquiv_symm_coeff_zero (f : 𝕎 k →ₐ[ℤ_[p]] 𝕎 R) (x : 𝕎 k) :
    (mapAlgHomEquiv p k R).symm f (x.coeff 0) = (f x).coeff 0 :=
  mapHomEquiv_symm_coeff_zero (f : 𝕎 k →+* 𝕎 R) x

/-- The reduction of a `ℤ_p`-algebra homomorphism `f : 𝕎 k → 𝕎 R` sends `a` to the `0`-th
coordinate of `f [a]`. -/
theorem mapAlgHomEquiv_symm_apply (f : 𝕎 k →ₐ[ℤ_[p]] 𝕎 R) (a : k) :
    (mapAlgHomEquiv p k R).symm f a = (f (teichmuller p a)).coeff 0 := by
  rw [← mapAlgHomEquiv_symm_coeff_zero, teichmuller_coeff_zero]

end AlgHom

section End

variable (p) (k : Type*) [CommRing k] [CharP k p] [PerfectRing k p] [Algebra (ZMod p) k]
  [Algebra ℤ_[p] (WittVector p k)]

/-- For `k` a perfect ring of characteristic `p`, `g ↦ WittVector.map g` is an isomorphism from the
monoid of `𝔽_p`-algebra endomorphisms of `k` to that of `ℤ_p`-algebra endomorphisms of `𝕎 k`. -/
def mapEndEquiv : (k →ₐ[ZMod p] k) ≃* (𝕎 k →ₐ[ℤ_[p]] 𝕎 k) :=
  { mapAlgHomEquiv p k k with
    map_mul' := fun g h ↦ AlgHom.ext fun x ↦ WittVector.ext fun n ↦ by simp [map_coeff] }

/-- For `k` a perfect ring of characteristic `p`, `g ↦ WittVector.map g` is an isomorphism from the
group of `𝔽_p`-algebra automorphisms of `k` to that of `ℤ_p`-algebra automorphisms of `𝕎 k`. -/
def mapAutEquiv : (k ≃ₐ[ZMod p] k) ≃* (𝕎 k ≃ₐ[ℤ_[p]] 𝕎 k) :=
  (AlgEquiv.algHomUnitsEquiv (ZMod p) k).symm.trans
    ((Units.mapEquiv (mapEndEquiv p k)).trans (AlgEquiv.algHomUnitsEquiv ℤ_[p] (𝕎 k)))

variable {p k}

@[simp]
theorem mapEndEquiv_apply (g : k →ₐ[ZMod p] k) (x : 𝕎 k) :
    mapEndEquiv p k g x = map (g : k →+* k) x :=
  mapAlgHomEquiv_apply g x

@[simp]
theorem mapEndEquiv_symm_coeff_zero (f : 𝕎 k →ₐ[ℤ_[p]] 𝕎 k) (x : 𝕎 k) :
    (mapEndEquiv p k).symm f (x.coeff 0) = (f x).coeff 0 :=
  mapAlgHomEquiv_symm_coeff_zero f x

/-- The reduction of a `ℤ_p`-algebra endomorphism `f` of `𝕎 k` sends `a` to the `0`-th coordinate of
`f [a]`. -/
theorem mapEndEquiv_symm_apply (f : 𝕎 k →ₐ[ℤ_[p]] 𝕎 k) (a : k) :
    (mapEndEquiv p k).symm f a = (f (teichmuller p a)).coeff 0 := by
  rw [← mapEndEquiv_symm_coeff_zero, teichmuller_coeff_zero]

@[simp]
theorem mapAutEquiv_apply (g : k ≃ₐ[ZMod p] k) (x : 𝕎 k) :
    mapAutEquiv p k g x = map (g : k →+* k) x :=
  mapEndEquiv_apply (g : k →ₐ[ZMod p] k) x

@[simp]
theorem mapAutEquiv_symm_coeff_zero (f : 𝕎 k ≃ₐ[ℤ_[p]] 𝕎 k) (x : 𝕎 k) :
    (mapAutEquiv p k).symm f (x.coeff 0) = (f x).coeff 0 :=
  mapEndEquiv_symm_coeff_zero (f : 𝕎 k →ₐ[ℤ_[p]] 𝕎 k) x

/-- The reduction of a `ℤ_p`-algebra automorphism `f` of `𝕎 k` sends `a` to the `0`-th coordinate of
`f [a]`. -/
theorem mapAutEquiv_symm_apply (f : 𝕎 k ≃ₐ[ℤ_[p]] 𝕎 k) (a : k) :
    (mapAutEquiv p k).symm f a = (f (teichmuller p a)).coeff 0 := by
  rw [← mapAutEquiv_symm_coeff_zero, teichmuller_coeff_zero]

/-- The Frobenius `a ↦ a ^ p` of `k` corresponds to the Witt-vector Frobenius of `𝕎 k`. -/
theorem mapEndEquiv_frobeniusAlgHom_apply (x : 𝕎 k) :
    mapEndEquiv p k (FiniteField.frobeniusAlgHom (ZMod p) k) x = frobenius x := by
  ext n
  simp [map_coeff, coeff_frobenius_charP]

end End

end WittVector
