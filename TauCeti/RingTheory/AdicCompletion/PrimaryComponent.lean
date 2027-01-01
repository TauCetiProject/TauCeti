/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.Primary.Basic
public import TauCeti.Algebra.Module.Torsion.BoundedPow
public import TauCeti.Algebra.Module.Torsion.PrimaryComponent
public import TauCeti.RingTheory.AdicCompletion.Exactness
public import TauCeti.RingTheory.AdicCompletion.Nilpotent
public import TauCeti.RingTheory.AdicCompletion.Regular.Basic
import TauCeti.Algebra.Group.Primary.Card
import TauCeti.Algebra.Module.Submodule.Pointwise.IdealSpanSingletonPow
import TauCeti.GroupTheory.Exponent.Coprime

/-!
# Parameter-power torsion and principal-adic completion

Let `T` be the submodule of elements killed by a power of `r` in an `R`-module `M`.
If `T` is complete for `(r)`, the canonical map to the completion identifies `T` with the
parameter-power torsion of the completion of `M`. In particular this holds when a single
power of `r` kills `T`, and hence when `M` is Noetherian. Neither completeness of `R` nor
separatedness of `M` is required.

The quotient `M / T` is `r`-torsion-free, so its completion is also `r`-torsion-free.
Exactness of completion of `0 → T → M → M / T → 0` then identifies all the torsion in the
completed module. This permits removing bounded parameter-power torsion in comparisons of
ordinary completions with formal sections.

Without any completeness assumption, a single level of an element of the completion can show that
no power of `r` kills it: if `r ^ k` kills `x`, then each level of `x` is the class of an element
of `M` that `r ^ k` kills.

For an abelian group `A` of finite exponent and a natural number `n`, the `n`-adic completion of
`A` is its `n`-primary component `A[n^∞]`. Indeed the exponent divides `n ^ N * m` with `m` prime to
`n`, and multiplication by `m` is invertible on the completion, so `n ^ N` kills the completion.

## Main results

* `TauCeti.isAdicComplete_of_forall_pow_smul_eq_zero`: a module killed by a power of `r`
  is complete.
* `TauCeti.Module.HasBoundedPowTorsion.isAdicComplete_primaryComponent`: bounded parameter-power
  torsion is complete.
* `AdicCompletion.primaryComponentEquiv`: if the parameter-power torsion of `M` is complete, it is
  the parameter-power torsion of the completion.
* `AdicCompletion.exists_pow_smul_eq_zero_and_mkQ_eq_eval`: if `r ^ k • x = 0`, then every level
  of `x` is the class of an element of `M` that `r ^ k` kills.
* `AdicCompletion.pow_smul_ne_zero_of_forall_mkQ_ne_eval`: if one level of `x` is not the class of
  an element of `M` killed by a power of `r`, then no power of `r` kills `x`.
* `AdicCompletion.apply_ne_zero_of_isLocalizedModule_of_forall_mkQ_ne_eval`: under the same
  hypothesis, `x` has nonzero image in every localization of the completion at the powers of `r`.
* `TauCeti.AddCommGroup.primaryComponentEquivAdicCompletion`: the `n`-primary component of an
  abelian group of finite exponent is its `n`-adic completion, through the canonical map.
* `TauCeti.natCard_adicCompletion_span_singleton`: the `p`-adic completion of a finite abelian
  group `A` has `p ^ v_p(#A)` elements.

## References

* The Stacks Project, Lemma 52.3.2 (0BLD), cohomology and completion with stabilized
  parameter-power torsion, and Lemma 52.12.7 (0EII), formal sections.
* The completion construction used here is Mathlib's `AdicCompletion`, by Kenny Lau,
  Judith Ludwig, Christian Merten, and Jiedong Jiang.
-/

public section

open Function Submodule
open Pointwise

namespace Ideal

/-- A finite module consisting of ideal-power torsion is complete for that ideal. -/
theorem isAdicComplete_of_primaryComponent_eq_top {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] {I : Ideal R}
    (h : I.primaryComponent M = ⊤) : IsAdicComplete I M := by
  obtain ⟨k, hk⟩ := I.exists_le_torsionBySet_pow_of_le_primaryComponent
    Module.Finite.fg_top h.ge
  have hkill : I ^ k • (⊤ : Submodule R M) = ⊥ := by
    apply eq_bot_iff.mpr
    refine Submodule.smul_le.mpr fun a ha x hx ↦ ?_
    rw [Submodule.mem_bot]
    exact (Submodule.mem_torsionBySet_iff _ _).mp (hk hx) ⟨a, ha⟩
  exact TauCeti.isAdicComplete_of_pow_smul_eq_bot hkill

/-- A finite ideal-power torsion submodule is complete for that ideal. -/
instance isAdicComplete_primaryComponent_of_finite {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] (I : Ideal R) [Module.Finite R (I.primaryComponent M)] :
    IsAdicComplete I (I.primaryComponent M) :=
  isAdicComplete_of_primaryComponent_eq_top I.primaryComponent_primaryComponent_eq_top

end Ideal

/-- A module killed by a power of `r` is complete for `(r)`. -/
theorem TauCeti.isAdicComplete_of_forall_pow_smul_eq_zero {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] {r : R} {n : ℕ} (h : ∀ x : M, r ^ n • x = 0) :
    IsAdicComplete (Ideal.span {r}) M := by
  refine TauCeti.isAdicComplete_of_pow_smul_eq_bot (k := n) ?_
  rw [Submodule.ideal_span_singleton_pow_smul, Submodule.eq_bot_iff]
  intro y hy
  obtain ⟨x, -, rfl⟩ := Submodule.mem_smul_pointwise_iff_exists _ _ _ |>.mp hy
  exact h x

/-- If `M` has bounded `r`-power torsion, this torsion is complete for `(r)`. -/
theorem TauCeti.Module.HasBoundedPowTorsion.isAdicComplete_primaryComponent {R M : Type*}
    [CommRing R] [AddCommGroup M] [Module R M] {r : R}
    (h : TauCeti.Module.HasBoundedPowTorsion M r) :
    IsAdicComplete (Ideal.span {r}) ((Ideal.span {r}).primaryComponent M) := by
  obtain ⟨n, hn⟩ := TauCeti.Module.hasBoundedPowTorsion_iff.mp h
  refine TauCeti.isAdicComplete_of_forall_pow_smul_eq_zero (n := n) fun x ↦ ?_
  obtain ⟨k, hk⟩ := (Ideal.mem_primaryComponent_span_singleton_iff r).mp x.property
  rw [Subtype.ext_iff, Submodule.coe_smul, Submodule.coe_zero, hn x k hk]

namespace AdicCompletion

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {r : R}

/-- If `r ^ k` kills an element `x` of the `(r)`-adic completion of `M`, then for every `n` the
level `n` of `x` is the class of an element of `M` that `r ^ k` kills. -/
theorem exists_pow_smul_eq_zero_and_mkQ_eq_eval (x : AdicCompletion (Ideal.span {r}) M) {k : ℕ}
    (hx : r ^ k • x = 0) (n : ℕ) :
    ∃ t : M, r ^ k • t = 0 ∧
      Submodule.mkQ (Ideal.span {r} ^ n • ⊤ : Submodule R M) t = eval (Ideal.span {r}) M n x := by
  have hpow (m : ℕ) : (Ideal.span {r} ^ m • ⊤ : Submodule R M) = r ^ m • ⊤ := by
    rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul]
  obtain ⟨a, ha⟩ := Submodule.mkQ_surjective _ (eval (Ideal.span {r}) M (n + k) x)
  have hka : Submodule.mkQ (Ideal.span {r} ^ (n + k) • ⊤ : Submodule R M) (r ^ k • a) = 0 := by
    rw [map_smul, ha, ← map_smul, hx, _root_.map_zero]
  rw [← LinearMap.mem_ker, Submodule.ker_mkQ, hpow, Submodule.mem_smul_pointwise_iff_exists] at hka
  obtain ⟨y, -, hy⟩ := hka
  refine ⟨a - r ^ n • y, ?_, ?_⟩
  · rw [smul_sub, smul_smul, ← pow_add, Nat.add_comm k n, hy]
    exact sub_self _
  · have hry : Submodule.mkQ (Ideal.span {r} ^ n • ⊤ : Submodule R M) (r ^ n • y) = 0 := by
      rw [← LinearMap.mem_ker, Submodule.ker_mkQ, hpow]
      exact Submodule.smul_mem_pointwise_smul y _ ⊤ Submodule.mem_top
    simp only [map_sub, hry, sub_zero, eval_apply]
    rw [← transitionMap_comp_eval_apply _ _ (Nat.le_add_right n k) x, ← eval_apply, ← ha]
    simp

/-- Let `x` be an element of the `(r)`-adic completion of `M`, and suppose that its level `n` is
not the class of any element of `M` that a power of `r` kills. Then `r ^ k • x ≠ 0` for every
`k`. -/
theorem pow_smul_ne_zero_of_forall_mkQ_ne_eval (x : AdicCompletion (Ideal.span {r}) M) (n : ℕ)
    (hx : ∀ (k : ℕ) (t : M), r ^ k • t = 0 →
      Submodule.mkQ (Ideal.span {r} ^ n • ⊤ : Submodule R M) t ≠ eval (Ideal.span {r}) M n x)
    (k : ℕ) : r ^ k • x ≠ 0 := fun hk ↦ by
  obtain ⟨t, ht, htx⟩ := exists_pow_smul_eq_zero_and_mkQ_eq_eval x hk n
  exact hx k t ht htx

/-- Let `x` be an element of the `(r)`-adic completion of `M`, and suppose that its level `n` is
not the class of any element of `M` that a power of `r` kills. Then `x` has nonzero image under
every localization map `f` of the completion at the powers of `r`. -/
theorem apply_ne_zero_of_isLocalizedModule_of_forall_mkQ_ne_eval
    {N : Type*} [AddCommMonoid N] [Module R N]
    (f : AdicCompletion (Ideal.span {r}) M →ₗ[R] N) [IsLocalizedModule (Submonoid.powers r) f]
    (x : AdicCompletion (Ideal.span {r}) M) (n : ℕ)
    (hx : ∀ (k : ℕ) (t : M), r ^ k • t = 0 →
      Submodule.mkQ (Ideal.span {r} ^ n • ⊤ : Submodule R M) t ≠ eval (Ideal.span {r}) M n x) :
    f x ≠ 0 := by
  intro hfx
  obtain ⟨⟨_, k, rfl⟩, hk⟩ := (IsLocalizedModule.eq_zero_iff (Submonoid.powers r) f).1 hfx
  rw [Submonoid.smul_def] at hk
  exact pow_smul_ne_zero_of_forall_mkQ_ne_eval x n hx k hk

variable (r)

/-- If the parameter-power torsion of `M` is already complete, completion induces a
bijection on parameter-power torsion. The map is the restriction of the canonical completion
map, not an unspecified identification. -/
theorem primaryComponent_map_of_bijective_of_isAdicComplete
    [IsAdicComplete (Ideal.span {r}) ((Ideal.span {r}).primaryComponent M)] :
    Bijective (Ideal.primaryComponent.map (Ideal.span {r}) (of (Ideal.span {r}) M)) := by
  let I := Ideal.span {r}
  let T := I.primaryComponent M
  have hreg : IsSMulRegular (M ⧸ T) r :=
    (Ideal.primaryComponent_span_singleton_eq_bot_iff r).mp
      (Ideal.primaryComponent_quotient_primaryComponent
        (Submodule.fg_span (Set.finite_singleton r)))
  have hex := map_span_singleton_exact_of_isSMulRegular
    (LinearMap.exact_subtype_mkQ T) T.mkQ_surjective hreg
  have hinj := map_span_singleton_injective_of_isSMulRegular
    T.injective_subtype (LinearMap.exact_subtype_mkQ T) hreg
  constructor
  · intro x y hxy
    apply of_injective I T
    apply hinj
    have h := congrArg Subtype.val hxy
    rw [map_of, map_of]
    simpa only [Ideal.primaryComponent.map_apply_coe, Submodule.subtype_apply] using h
  · intro y
    have hy : map I T.mkQ (y : AdicCompletion I M) = 0 := by
      have hmem := I.primaryComponent_map_mem ((map I T.mkQ).restrictScalars R) y
      have hzero : I.primaryComponent (AdicCompletion I (M ⧸ T)) = ⊥ :=
        (Ideal.primaryComponent_span_singleton_eq_bot_iff r).mpr hreg.adicCompletion
      simpa only [hzero, Submodule.mem_bot, LinearMap.restrictScalars_apply] using hmem
    obtain ⟨z, hz⟩ := (hex (y : AdicCompletion I M)).mp hy
    obtain ⟨t, rfl⟩ := of_surjective I T z
    refine ⟨t, Subtype.ext ?_⟩
    simpa only [Ideal.primaryComponent.map_apply_coe, Submodule.subtype_apply] using
      (map_of I T.subtype t).symm.trans hz

/-- Bounded parameter-power torsion is unchanged by principal-adic completion. There are
no Noetherian or finite-generation hypotheses: only the torsion submodule must be killed by
a uniform power of the defining ideal. -/
theorem primaryComponent_map_of_bijective_of_pow_smul_eq_bot {k : ℕ}
    (hk : (Ideal.span {r}) ^ k •
      (⊤ : Submodule R ((Ideal.span {r}).primaryComponent M)) = ⊥) :
    Bijective (Ideal.primaryComponent.map (Ideal.span {r}) (of (Ideal.span {r}) M)) := by
  let := TauCeti.isAdicComplete_of_pow_smul_eq_bot hk
  exact primaryComponent_map_of_bijective_of_isAdicComplete r

/-- If the parameter-power torsion is complete, principal-adic completion identifies it with
the torsion of the completion. In particular this applies when the torsion submodule is finite.
The underlying map is induced by `AdicCompletion.of`. -/
noncomputable def primaryComponentEquiv
    [IsAdicComplete (Ideal.span {r}) ((Ideal.span {r}).primaryComponent M)] :
    (Ideal.span {r}).primaryComponent M ≃ₗ[R]
      (Ideal.span {r}).primaryComponent (AdicCompletion (Ideal.span {r}) M) :=
  LinearEquiv.ofBijective (Ideal.primaryComponent.map (Ideal.span {r})
    (of (Ideal.span {r}) M)) (primaryComponent_map_of_bijective_of_isAdicComplete r)

/-- The torsion comparison sends an element to its canonical image in the completion. -/
@[simp]
theorem coe_primaryComponentEquiv_apply
    [IsAdicComplete (Ideal.span {r}) ((Ideal.span {r}).primaryComponent M)]
    (x : (Ideal.span {r}).primaryComponent M) :
    (primaryComponentEquiv r x : AdicCompletion (Ideal.span {r}) M) =
      of (Ideal.span {r}) M (x : M) := by
  rw [primaryComponentEquiv, LinearEquiv.ofBijective_apply, Ideal.primaryComponent.map_apply_coe]

/-- Applying the canonical completion map to the inverse torsion comparison recovers the
original torsion element of the completion. -/
@[simp]
theorem of_coe_primaryComponentEquiv_symm_apply
    [IsAdicComplete (Ideal.span {r}) ((Ideal.span {r}).primaryComponent M)]
    (y : (Ideal.span {r}).primaryComponent (AdicCompletion (Ideal.span {r}) M)) :
    of (Ideal.span {r}) M ((primaryComponentEquiv r).symm y : M) = y := by
  rw [← coe_primaryComponentEquiv_apply, LinearEquiv.apply_symm_apply]

omit r in
/-- If `r ^ N * m` kills `M` and `m` is prime to `r`, then `r ^ N` kills the `(r)`-adic completion
of `M`. -/
theorem pow_smul_eq_zero_of_isCoprime {r m : R} {N : ℕ} (h : IsCoprime r m)
    (hM : ∀ x : M, (r ^ N * m) • x = 0) (t : AdicCompletion (Ideal.span {r}) M) :
    r ^ N • t = 0 := by
  -- `m` is regular on the completion, and `r ^ N * m` kills it
  refine (isSMulRegular_of_isCoprime h.symm).right_eq_zero_of_smul ?_
  rw [smul_smul, mul_comm]
  refine AdicCompletion.ext fun n ↦ ?_
  obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _ (t.val n)
  rw [val_smul_apply, val_zero_apply, ← hy, ← Submodule.Quotient.mk_smul, hM,
    Submodule.Quotient.mk_zero]

end AdicCompletion

/-! ### The adic completion of an abelian group of finite exponent -/

namespace TauCeti

namespace AddCommGroup

variable {n : ℕ} {A B : Type*} [AddCommGroup A] [AddCommGroup B]

/-- Every element of the `n`-adic completion of a group of finite exponent is killed by a power
of `n`. -/
private theorem primaryComponent_adicCompletion_eq_top (hA : AddMonoid.ExponentExists A) :
    (Ideal.span {(n : ℤ)}).primaryComponent (AdicCompletion (Ideal.span {(n : ℤ)}) A) = ⊤ := by
  obtain ⟨N, m, hm, h⟩ := hA.exists_coprime_forall_pow_mul_nsmul_eq_zero n
  exact Submodule.eq_top_iff'.mpr fun t ↦ (Ideal.mem_primaryComponent_span_singleton_iff _).mpr
    ⟨N, AdicCompletion.pow_smul_eq_zero_of_isCoprime (Nat.isCoprime_iff_coprime.mpr hm)
      (fun x ↦ mod_cast h x) t⟩

variable (n A) in
/-- **The `n`-primary component is the `n`-adic completion.** For an abelian group `A` of finite
exponent and a natural number `n`, prime or not, the canonical map `A → lim A ⧸ nᵏA` restricts to an
additive equivalence from the `n`-primary component of `A` onto its `n`-adic completion. -/
noncomputable def primaryComponentEquivAdicCompletion (hA : AddMonoid.ExponentExists A) :
    AddCommGroup.primaryComponent A n ≃+ AdicCompletion (Ideal.span {(n : ℤ)}) A :=
  have := (Module.hasBoundedPowTorsion_natCast_iff (R := ℤ).mpr
    (hA.hasBoundedPowTorsion n)).isAdicComplete_primaryComponent
  -- a subgroup and the `ℤ`-submodule it defines have the same elements, by definition
  ((LinearEquiv.ofEq _ _ (primaryComponent_toIntSubmodule_eq A n)).trans
    ((AdicCompletion.primaryComponentEquiv (n : ℤ)).trans
      (LinearEquiv.ofTop _ (primaryComponent_adicCompletion_eq_top hA)))).toAddEquiv

/-- The equivalence `A[n^∞] ≃ lim A ⧸ nᵏA` is the canonical map to the completion. -/
@[simp]
theorem primaryComponentEquivAdicCompletion_apply (hA : AddMonoid.ExponentExists A)
    (x : AddCommGroup.primaryComponent A n) :
    primaryComponentEquivAdicCompletion n A hA x =
      AdicCompletion.of (Ideal.span {(n : ℤ)}) A (x : A) := by
  have := (Module.hasBoundedPowTorsion_natCast_iff (R := ℤ).mpr
    (hA.hasBoundedPowTorsion n)).isAdicComplete_primaryComponent
  rw [primaryComponentEquivAdicCompletion]
  -- `x` is also an element of the `ℤ`-submodule `A[n^∞]`, by definition of that submodule
  exact AdicCompletion.coe_primaryComponentEquiv_apply (n : ℤ) _

/-- The canonical map to the completion sends the element of `A[n^∞]` corresponding to `t` to
`t`. -/
@[simp]
theorem of_coe_primaryComponentEquivAdicCompletion_symm_apply (hA : AddMonoid.ExponentExists A)
    (t : AdicCompletion (Ideal.span {(n : ℤ)}) A) :
    AdicCompletion.of (Ideal.span {(n : ℤ)}) A
      ((primaryComponentEquivAdicCompletion n A hA).symm t : A) = t := by
  rw [← primaryComponentEquivAdicCompletion_apply hA, AddEquiv.apply_symm_apply]

/-- **Naturality** of the equivalence between the `n`-primary component and the `n`-adic
completion. -/
theorem primaryComponentEquivAdicCompletion_primaryComponent (hA : AddMonoid.ExponentExists A)
    (hB : AddMonoid.ExponentExists B) (f : A →+ B) (x : AddCommGroup.primaryComponent A n) :
    primaryComponentEquivAdicCompletion n B hB (f.primaryComponent n x) =
      AdicCompletion.map _ f.toIntLinearMap (primaryComponentEquivAdicCompletion n A hA x) := by
  simp [AdicCompletion.map_of]

end AddCommGroup

/-- **The `p`-adic completion of a finite abelian group** has `p ^ v_p(#M)` elements, as many as
the `p`-primary component of `M`. -/
theorem natCard_adicCompletion_span_singleton (M : Type*) [AddCommGroup M] [Finite M] {p : ℕ}
    (hp : p.Prime) :
    Nat.card (AdicCompletion (Ideal.span {(p : ℤ)}) M) = p ^ (Nat.card M).factorization p := by
  rw [← Nat.card_congr (AddCommGroup.primaryComponentEquivAdicCompletion p M .of_finite).toEquiv,
    AddCommGroup.natCard_primaryComponent _ hp]

end TauCeti
