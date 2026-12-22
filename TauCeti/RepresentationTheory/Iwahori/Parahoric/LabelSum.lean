/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.Parabolic.CharacterSum
public import TauCeti.RepresentationTheory.Iwahori.Parahoric.ParahoricType
public import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.LabelChar.Idempotent
public import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.LabelChar.Twist
public import TauCeti.NumberTheory.MulChar.ThetaChar.MulEquiv
public import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.DetTwist.Basic
import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.LabelChar.Irreducible
import TauCeti.RepresentationTheory.CharacterTable.Values
import TauCeti.RepresentationTheory.LinearCharacter.Basic
import TauCeti.GroupTheory.Coset.Fiber

/-!
# The label sum of a vector of parahoric type

Let `R` be a local ring with finite residue field `k`, and `σ` a representation of `GL_ι(R)`
on `W`. Let `v ∈ W` have the parahoric type `(ψ, χ, x ↦ L (τ x y))`
(`Representation.HasParahoricType`), where `τ` is a representation of `GL_r(k)` on `V`, `L` an
injective linear map `V → W` and `y ∈ V` a vector not killed by the idempotent of the label `c`
(`HallAlgebra.labelIdempotent`). This file shows that the sum over `GL_ι(k)`, against the
conjugate of the Hall-algebra product of `labelChar T a` (`a` is `c` with its roots scaled by `u`,
where `ψ = θ_T(u)`) and the `χ l ∘ det` on the blocks `l + 1`, of the action of lifts on `v`
does not vanish.

By Frobenius reciprocity
(`HallAlgebra.sum_toClassFunction_prod_rankPart_inv_smul_apply_eq_zero_iff`) the sum is a sum
over the block upper triangular group. There the parahoric type evaluates each term: the
characters `χ l` cancel against their values at the inverse, `ψ` undoes the scaling of `c`, and
what is left is, through `L`, the idempotent of `c` applied to `y`.

## Main results

* `Representation.HasParahoricType.finsum_star_smul_ne_zero`: the label sum of a vector of
  parahoric type does not vanish.

## References

Adapted from the proof of `New.HasParahoricType.hasProductLabel` in
`src/Lib/GaloisRep/LocalGlobal/LocalFormTypes.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC).
There `R` is the ring of integers of a split completion and `σ` the right translation on forms.
-/

public section

open CategoryTheory MonoidalCategory IsLocalRing Matrix Polynomial TauCeti
  TauCeti.BlockTriangularGroup TauCeti.HallAlgebra

namespace Representation

variable {R : Type*} [CommRing R] [IsLocalRing R]
  {ι r : Type*} [Fintype ι] [DecidableEq ι] [Fintype r] [DecidableEq r] {s : ℕ}
  {W : Type*} [AddCommGroup W] [Module ℂ W]
  {σ : Representation ℂ (GL ι R) W} {v : W} {e : r ↪ ι} {b : ι → Fin (s + 1)}
  {ψ : MulChar (ResidueField R) ℂ} {χ : Fin s → MulChar (ResidueField R) ℂ}
  {F : GL r (ResidueField R) → W}

variable [Finite (ResidueField R)] {K : Type*} [Field K] [IsAlgClosed K]
  [Algebra (ResidueField R) K] {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The block characters of a product label are characters of representations: on block `0`,
`Ξ_a` for `a = c` with its roots scaled by `u`, and `χ l ∘ det` on block `l + 1`. -/
private theorem exists_character_eq_cons (T : MulChar K ℂ) {c : (ResidueField R)[X]}
    (hT : ∀ P : (ResidueField R)[X], Irreducible P → P ∣ c →
      Set.InjOn T {x | x ^ (Nat.card (ResidueField R) ^ P.natDegree - 1) = 1})
    (hc : SecondMoment.IsLabel c) (h0 : Fintype.card {i // b i = 0} = c.natDegree)
    (u : (ResidueField R)ˣ) (hψ : ψ = T.thetaCharHom u) (i : Fin (s + 1)) :
    ∃ V : FDRep ℂ (GL {j // b j = i} (ResidueField R)),
      V.character = (((Fin.cons (labelChar T (c.scaleRoots (u : ResidueField R)))
        fun l ↦ (χ l).detChar : Fin (s + 1) → HallAlgebra (ResidueField R)) i).toClassFunction
          {j // b j = i}).val := by
  obtain ⟨-, hsq, hc0⟩ := SecondMoment.isLabel_iff.mp hc
  cases i using Fin.cases with
  | zero =>
    obtain ⟨m, ρc, -, hρc⟩ := mem_irreducibleCharacters_iff.mp
      (toClassFunction_labelChar_mem_irreducibleCharacters T hT hsq hc0 h0)
    refine ⟨FDRep.ofLinearCharacter (ψ.toUnitHom.comp GeneralLinearGroup.det) ⊗ FDRep.of ρc,
      funext fun g ↦ ?_⟩
    rw [FDRep.char_tensor, Pi.mul_apply, FDRep.char_ofLinearCharacter, FDRep.character_of,
      hρc, Fin.cons_zero, MulChar.toClassFunction_labelChar_scaleRoots T u ψ
      (fun x ↦ by rw [hψ, MulChar.thetaCharHom_apply]) hc0 (IsAlgClosed.splits _)]
    simp [GeneralLinearGroup.val_det_apply]
  | succ l =>
    refine ⟨FDRep.ofLinearCharacter ((χ l).toUnitHom.comp GeneralLinearGroup.det),
      funext fun g ↦ ?_⟩
    rw [FDRep.char_ofLinearCharacter]
    simp [GeneralLinearGroup.val_det_apply]

/-- The terms of the parabolic sum: for `p` block upper triangular with block `0` equal to
`x = π p`, the block characters at `p⁻¹` times the action of a lift of `p` on `v` is
`Ξ_c(x⁻¹) • L (τ x y)`. -/
private theorem HasParahoricType.smul_apply_lift_eq (T : MulChar K ℂ) {c : (ResidueField R)[X]}
    (hc0 : c.coeff 0 ≠ 0) (u : (ResidueField R)ˣ) (hψ : ψ = T.thetaCharHom u)
    (τ : Representation ℂ (GL r (ResidueField R)) V) (L : V →ₗ[ℂ] W) {y : V}
    (h : σ.HasParahoricType v e b ψ χ fun x ↦ L (τ x y)) {ℓ : GL ι (ResidueField R) → GL ι R}
    (hℓ : ∀ x, GeneralLinearGroup.map (residue R) (ℓ x) = x)
    (p : blockTriangularGroup (ResidueField R) b) :
    (∏ i, (((Fin.cons (labelChar T (c.scaleRoots (u : ResidueField R))) fun l ↦ (χ l).detChar :
      Fin (s + 1) → HallAlgebra (ResidueField R)) i).toClassFunction {j // b j = i}).val
        (diagBlock b i p⁻¹)) • σ (ℓ p) v =
      ((labelChar T c).toClassFunction r).val (reindexDiagBlock h.eq_zero_iff_mem_range p)⁻¹ •
        L (τ (reindexDiagBlock h.eq_zero_iff_mem_range p) y) := by
  have hk : GeneralLinearGroup.map (residue R) (ℓ p) ∈ blockTriangularGroup _ b := by
    rw [hℓ]; exact p.property
  rw [h.apply_eq_of_mem (ℓ p) hk, show (⟨_, hk⟩ : blockTriangularGroup _ b) = p from
    Subtype.ext (hℓ p), smul_smul, smul_smul]
  congr 1
  let eS : Fin s ≃ (Finset.univ.erase (0 : Fin (s + 1)) : Finset (Fin (s + 1))) :=
    { toFun l := ⟨l.succ, Finset.mem_erase.mpr ⟨Fin.succ_ne_zero l, Finset.mem_univ _⟩⟩
      invFun a := a.val.pred (Finset.ne_of_mem_erase a.property)
      left_inv l := by simp
      right_inv a := Subtype.ext (by simp) }
  have hprod : ((detProdCharOn b (Finset.univ.erase 0) fun a ↦
      (χ (a.val.pred (Finset.ne_of_mem_erase a.property))).toUnitHom) p : ℂ) =
      ∏ l, χ l (diagBlock b l.succ p : Matrix {i // b i = l.succ} {i // b i = l.succ} _).det := by
    rw [detProdCharOn_apply, Units.coe_prod]
    exact (Fintype.prod_equiv eS _ _ fun l ↦ by
      simp [eS, GeneralLinearGroup.val_det_apply]).symm
  have hdet : ψ (GeneralLinearGroup.det (reindexDiagBlock h.eq_zero_iff_mem_range p) : _) =
      ψ (diagBlock b 0 p : Matrix {i // b i = 0} {i // b i = 0} _).det := by
    rw [reindexDiagBlock_apply, Equiv.det_reindexGL, GeneralLinearGroup.val_det_apply]
  have hΞc : ((labelChar T c).toClassFunction {i // b i = 0}).val (diagBlock b 0 p⁻¹) =
      ((labelChar T c).toClassFunction r).val (reindexDiagBlock h.eq_zero_iff_mem_range p)⁻¹ := by
    rw [toClassFunction_reindexGL _ ((Equiv.subtypeEquivRight h.eq_zero_iff_mem_range).trans
      e.toEquivRange.symm), map_inv, map_inv, ← reindexDiagBlock_apply]
  rw [hprod, hdet, Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, MulChar.toClassFunction_detChar]
  rw [MulChar.toClassFunction_labelChar_scaleRoots T u ψ
    (fun x ↦ by rw [hψ, MulChar.thetaCharHom_apply]) hc0 (IsAlgClosed.splits _), hΞc, map_inv]
  have h2 : (∏ l, χ l (diagBlock b l.succ p⁻¹ :
      Matrix {i // b i = l.succ} {i // b i = l.succ} _).det) *
      ∏ l, χ l (diagBlock b l.succ p : Matrix {i // b i = l.succ} {i // b i = l.succ} _).det =
        1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun l _ ↦ by rw [map_inv]; exact (χ l).map_det_inv_mul_map_det _
  have key (X A B C D : ℂ) (h₁ : A * B = 1) (h₂ : C * D = 1) : A * X * C * D * B = X := by
    linear_combination (X * A * B) * h₂ + X * h₁
  exact key _ _ _ _ _ (ψ.map_det_inv_mul_map_det (diagBlock b 0 p)) h2

open scoped Classical in
/-- **A parahoric type gives a label sum.** Let `v` have the parahoric type
`(ψ, χ, x ↦ L (τ x y))` with `L` injective and `y` not killed by the idempotent of `c`, let
`ψ = θ_T(u)`, and let `T` be injective on `{x : K | x ^ (|k| ^ deg P - 1) = 1}` for every
irreducible factor `P ∣ c`. Then the sum over `x ∈ GL_ι(k)` of `conj (Ξ x) • σ (ℓ x) v` does not
vanish, for `Ξ` the Hall-algebra product of `labelChar T (c.scaleRoots u)` and the `χ l ∘ det` in
the sizes of the blocks `l + 1`, and `ℓ` any lift of residue matrices. -/
theorem HasParahoricType.finsum_star_smul_ne_zero (T : MulChar K ℂ) {c : (ResidueField R)[X]}
    (hT : ∀ P : (ResidueField R)[X], Irreducible P → P ∣ c →
      Set.InjOn T {x | x ^ (Nat.card (ResidueField R) ^ P.natDegree - 1) = 1})
    (u : (ResidueField R)ˣ) (hψ : ψ = T.thetaCharHom u)
    (τ : Representation ℂ (GL r (ResidueField R)) V) (L : V →ₗ[ℂ] W) (hL : Function.Injective L)
    {y : V} (hy : τ.asAlgebraHom (labelIdempotent T r c) y ≠ 0)
    (h : σ.HasParahoricType v e b ψ χ fun x ↦ L (τ x y))
    {ℓ : GL ι (ResidueField R) → GL ι R}
    (hℓ : ∀ x, GeneralLinearGroup.map (residue R) (ℓ x) = x) :
    ∑ᶠ x, star (((labelChar T (c.scaleRoots (u : ResidueField R)) *
      ∏ l, rankPart (Fintype.card {i // b i = l.succ}) (χ l).detChar).toClassFunction ι).val x) •
        σ (ℓ x) v ≠ 0 := by
  intro hzero
  let _ : Fintype (ResidueField R) := Fintype.ofFinite _
  -- `c` is a label of degree `|r|`, since its idempotent does not vanish.
  obtain ⟨hc, hcr⟩ := isLabel_and_natDegree_eq_of_labelIdempotent_ne_zero (n := r) (c := c) T
    fun h0 ↦ hy (by simp [h0])
  have h0 : Fintype.card {i // b i = 0} = Fintype.card r :=
    Fintype.card_congr ((Equiv.subtypeEquivRight h.eq_zero_iff_mem_range).trans
      e.toEquivRange.symm)
  -- The label character is the product over the blocks of `F`.
  let F : Fin (s + 1) → HallAlgebra (ResidueField R) :=
    Fin.cons (labelChar T (c.scaleRoots (u : ResidueField R))) fun l ↦ (χ l).detChar
  have hΞ : labelChar T (c.scaleRoots (u : ResidueField R)) *
      ∏ l, rankPart (Fintype.card {i // b i = l.succ}) (χ l).detChar =
      ∏ i, rankPart (Fintype.card {j // b j = i}) (F i) := by
    rw [Fin.prod_univ_succ]
    simp only [F, Fin.cons_zero, Fin.cons_succ]
    rw [h0, ← hcr, ← natDegree_scaleRoots c (u : ResidueField R), rankPart_labelChar]
  have hF (i : Fin (s + 1)) (_ : i ∈ Finset.univ) :=
    exists_character_eq_cons (χ := χ) T hT hc (h0.trans hcr.symm) u hψ i
  have hs : ∀ i, b i ∈ (Finset.univ : Finset (Fin (s + 1))) := fun _ ↦ Finset.mem_univ _
  -- By Frobenius reciprocity the sum over `GL_ι(k)` gives a sum over the parabolic subgroup.
  have hsum : ∑ g, ((∏ i, rankPart (Fintype.card {j // b j = i}) (F i)).toClassFunction ι).val
      g⁻¹ • σ (ℓ g) v = 0 := by
    rw [finsum_eq_sum_of_fintype, hΞ] at hzero
    simpa only [star_toClassFunction_prod_rankPart b F hs hF] using hzero
  have hD := (sum_toClassFunction_prod_rankPart_inv_smul_apply_eq_zero_iff b F hs hF
    (fun g ↦ σ (ℓ g))
    (apply_apply_lift_of_forall_map_residue_eq_one
      (fun _ hk ↦ h.apply_eq_self_of_map_residue_eq_one hk) hℓ)).mp hsum 1
  have hc0 : c.coeff 0 ≠ 0 := (SecondMoment.isLabel_iff.mp hc).2.2
  simp only [mul_one, F, h.smul_apply_lift_eq T hc0 u hψ τ L hℓ] at hD
  -- The block `0` map is onto: extend by `1` outside block `0`.
  have hsurj : Function.Surjective
      (reindexDiagBlock (R := ResidueField R) h.eq_zero_iff_mem_range) := by
    intro x
    obtain ⟨p, hp⟩ := diagBlocks_surjective (R := ResidueField R) (b := b) (Pi.mulSingle 0
      ((((Equiv.subtypeEquivRight h.eq_zero_iff_mem_range).trans e.toEquivRange.symm).reindexGL
        (ResidueField R)).symm x))
    refine ⟨p, ?_⟩
    rw [reindexDiagBlock_apply, ← diagBlocks_apply, hp, Pi.mulSingle_eq_same,
      MulEquiv.apply_symm_apply]
  -- Each value of the block `0` map is taken equally often, so the sum over `GL_r(k)` vanishes.
  have hfib := (reindexDiagBlock h.eq_zero_iff_mem_range).sum_comp_of_surjective hsurj
    fun x ↦ ((labelChar T c).toClassFunction r).val x⁻¹ • L (τ x y)
  rw [hD, eq_comm, ← Nat.cast_smul_eq_nsmul ℂ, smul_eq_zero, Nat.cast_eq_zero] at hfib
  refine hy (asAlgebraHom_labelIdempotent_apply_eq_zero T hc hcr τ (hL ?_))
  rw [map_zero, map_sum]
  simpa only [map_smul] using hfib.resolve_left Nat.card_pos.ne'

end Representation
