/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.Triangular
public import TauCeti.NumberTheory.HeckeRing.GLn.DiscreteValuationRing.Minuscule
public import TauCeti.NumberTheory.LocalField.NormalizedValuation
public import TauCeti.RepresentationTheory.Smooth.Admissible
public import TauCeti.RepresentationTheory.Whittaker.Model
import TauCeti.Algebra.AlgebraicGroup.CongruenceSubgroup.LocalField
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.CentralTorus
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.Unipotent
import TauCeti.NumberTheory.LocalField.Uniformizer
import TauCeti.RepresentationTheory.Smooth.Jacquet.GeneralLinear

/-!
# Whittaker functions and Jacquet modules of `GLₙ`

Let `F` be a nonarchimedean local field, `ρ` a smooth representation of `GLₙ₊₁(F)` on `V`, and `N`
the unipotent radical of the maximal parabolic subgroup with the blocks `{0, …, r}` and
`{r + 1, …, n}`. The Whittaker function of a vector of `V(N)`, the kernel of `V → V_N`, vanishes at
`diag(t₀, …, tₙ)` if `tᵣ / tᵣ₊₁` is small: for `u ∈ N` the Whittaker functions of `ρ(u) v` and `v`
differ at `t` by the factor `ψ(tᵣ uᵣ,ᵣ₊₁ / tᵣ₊₁)`.

If `ρ` is admissible and finitely generated, over a field in which the order `q` of the residue
field of `F` is not zero, then `diag(π, …, π, 1, …, 1)`, with `r + 1` entries `π`, acts on the
Jacquet module `V_N` with a monic polynomial equation `P`. So `P` of this matrix maps every vector
to one whose Whittaker functions vanish for small `tᵣ / tᵣ₊₁`. This is how the asymptotic behaviour
of Whittaker functions on the torus is determined by the Jacquet modules, and it is the reason for
the rationality of the local Rankin–Selberg integrals.

## Main results

* `Representation.exists_forall_whittakerMap_diagonal_eq_zero_of_mem_coinvariantsKer`: Whittaker
  functions of vectors of `V(N)`.
* `Representation.exists_monic_forall_exists_whittakerMap_aeval_minusculeDiag_eq_zero`: the monic
  polynomial `P`, which depends neither on the vector nor on the Whittaker functional nor on the
  additive character.

## References

* J. W. Cogdell, *Lectures on L-functions, converse theorems, and functoriality for GLₙ*, in
  *Lectures on Automorphic L-functions*, Fields Institute Monographs 20 (2004), Lecture 6.
* H. Jacquet, I. I. Piatetski-Shapiro, J. A. Shalika, *Rankin–Selberg convolutions*, Amer. J. Math.
  105 (1983), 367–464, §2.
-/

public section

open Matrix TauCeti Topology ValuativeRel
open scoped MonoidAlgebra

namespace Representation

variable {V F : Type*} [AddCommGroup V] {n : ℕ} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- If `ψ` is trivial near `0`, then `ψ(∑ tᵢ aᵢ / tᵢ₊₁) = 1` as soon as `ord tᵢ - ord tᵢ₊₁` is large
for all `i` with `aᵢ ≠ 0`. -/
private theorem exists_forall_apply_sum_eq_one {k : Type*} [CommMonoid k] {ψ : AddChar F k}
    (hψ : n ≠ 0 → ∀ᶠ y in 𝓝 (0 : F), ψ y = 1) (a : Fin n → F) :
    ∃ c : ℤ, ∀ t : Fin (n + 1) → Fˣ,
      (∀ i, a i ≠ 0 → c + (normalizedValuation F (t i.succ)).toAdd ≤
        (normalizedValuation F (t i.castSucc)).toAdd) →
      ψ (∑ i : Fin n, t i.castSucc * a i * ((t i.succ)⁻¹ : Fˣ)) = 1 := by
  have hc (i : Fin n) : ∃ c : ℤ, ∀ b : Fˣ, c ≤ (normalizedValuation F b).toAdd →
      ψ (b * a i) = 1 := by
    obtain ⟨d, -, hd⟩ := (hasBasis_nhds_zero_valuation_le_uniformizer_zpow F).mem_iff.1
      (hψ i.pos.ne')
    rcases eq_or_ne (a i) 0 with h0 | h0
    · exact ⟨0, fun b _ ↦ by rw [h0, mul_zero, ψ.map_zero_eq_one]⟩
    · refine ⟨d - (normalizedValuation F (Units.mk0 _ h0)).toAdd, fun b hb ↦ hd ?_⟩
      have := (valuation_le_uniformizer_zpow_iff (b * Units.mk0 _ h0) d).2 (by
        rw [map_mul, toAdd_mul]; lia)
      simpa using this
  choose c hc using hc
  obtain ⟨c₀, hc₀⟩ := (Set.finite_range c).bddAbove
  refine ⟨c₀, fun t ht ↦ Finset.sum_induction _ (ψ · = 1) (fun a b ha hb ↦ ?_) ψ.map_zero_eq_one
    fun i _ ↦ ?_⟩
  · rw [ψ.map_add_eq_mul, ha, hb, one_mul]
  rcases eq_or_ne (a i) 0 with h0 | h0
  · rw [h0, mul_zero, zero_mul, ψ.map_zero_eq_one]
  · have := hc i (t i.castSucc / t i.succ) (by
      have := ht i h0
      have := hc₀ ⟨i, rfl⟩
      rw [map_div, toAdd_div]
      lia)
    rw [← this, Units.val_div_eq_div_val, Units.val_inv_eq_inv_val]
    congr 1
    ring

/-- **Whittaker functions of vectors in `V(N)`.** Let `N` be the unipotent radical of the block
upper triangular matrices for the blocks `i ≤ r` and `r < i`. If `w` lies in the kernel of
`V → V_N`, then there is an integer `c` such that, for every Whittaker functional, the Whittaker
function of `w` vanishes at `diag(t₀, …, tₙ)` if `c + ord tᵣ₊₁ ≤ ord tᵣ`. For `r = n` there is no
condition on `t`; then `N` is trivial and `w = 0`. -/
theorem exists_forall_whittakerMap_diagonal_eq_zero_of_mem_coinvariantsKer {k : Type*}
    [CommRing k] [NoZeroDivisors k] [Module k V]
    {ρ : Representation k (GL (Fin (n + 1)) F) V} [IsSmooth ρ] {ψ : AddChar F kˣ}
    {r : Fin (n + 1)} {w : V}
    (hw : w ∈ Coinvariants.ker
      (ρ.comp (unitriangularSubgroup (fun i : Fin (n + 1) ↦ decide (r < i)) F).subtype)) :
    ∃ c : ℤ, ∀ (ℓ : ρ.whittakerFunctionals ψ) (t : Fin (n + 1) → Fˣ),
      (∀ i : Fin n, i.castSucc = r → c + (normalizedValuation F (t i.succ)).toAdd ≤
        (normalizedValuation F (t i.castSucc)).toAdd) →
      (whittakerMap ℓ w).val (GeneralLinearGroup.diagonal t) = 0 := by
  induction hw using Submodule.span_induction with
  | zero => exact ⟨0, fun ℓ t _ ↦ by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨c, hc⟩ := hx
    obtain ⟨d, hd⟩ := hy
    refine ⟨max c d, fun ℓ t ht ↦ ?_⟩
    have h₁ := hc ℓ t fun i hi ↦ (by gcongr; exact le_max_left c d : _ ≤ _).trans (ht i hi)
    have h₂ := hd ℓ t fun i hi ↦ (by gcongr; exact le_max_right c d : _ ≤ _).trans (ht i hi)
    simp only [whittakerMap_apply_apply] at h₁ h₂ ⊢
    rw [map_add, map_add, h₁, h₂, add_zero]
  | smul a x _ hx =>
    obtain ⟨c, hc⟩ := hx
    refine ⟨c, fun ℓ t ht ↦ ?_⟩
    have h := hc ℓ t ht
    simp only [whittakerMap_apply_apply] at h ⊢
    rw [map_smul, map_smul, h, smul_zero]
  | mem x hx =>
    obtain ⟨⟨⟨u, hu⟩, v⟩, rfl⟩ := hx
    have hub := blockUnitriangular_iff_forall_le.1 ((mem_unitriangularSubgroup _).1 hu)
    have hu0 (i : Fin n) (hi : i.castSucc ≠ r) : u i.castSucc i.succ = 0 := by
      rw [hub i.castSucc i.succ ?_, one_apply_ne i.castSucc_lt_succ.ne]
      have : r < i.succ → r < i.castSucc := fun h ↦
        lt_of_le_of_ne (Fin.le_castSucc_iff.2 h) (Ne.symm hi)
      simpa [Bool.le_iff_imp] using this
    by_cases hgen : ρ.IsWhittakerGeneric ψ
    swap
    · refine ⟨0, fun ℓ t _ ↦ ?_⟩
      have : ℓ = 0 := Subtype.ext (by
        by_contra h
        exact hgen (isWhittakerGeneric_iff_exists.2 ⟨ℓ, ℓ.property, h⟩))
      simp [this]
    obtain ⟨c, hc⟩ := exists_forall_apply_sum_eq_one (ψ := ψ) (fun hn ↦
      have : NeZero n := ⟨hn⟩
      hgen.eventually_apply_eq_one) fun i ↦ u i.castSucc i.succ
    refine ⟨c, fun ℓ t ht ↦ ?_⟩
    have h := whittakerMap_apply_diagonal_mul_mul ℓ v t
      (unitriangularSubgroup_le_upperUnitriangularGroup
        (fun i j hij ↦ Bool.le_iff_imp.2 (by simpa using fun h : r < i ↦ h.trans_le hij)) hu) 1
    rw [hc t fun i hi ↦ ht i (not_imp_comm.1 (hu0 i) hi), Units.val_one, one_mul, mul_one,
      mul_one] at h
    simp only [whittakerMap_apply_apply, map_mul, mul_apply_eq_comp] at h ⊢
    simp [h]

/-- **Finiteness of Whittaker functions on the torus.** Let `ρ` be a finitely generated admissible
representation of `GLₙ₊₁(F)` over a field in which the order `q` of the residue field is not zero,
and `a = diag(π, …, π, 1, …, 1)`, with the last `π` in position `r`. There is a monic polynomial
`P`, depending only on `ρ`, `π` and `r`, such that for every vector `v` the Whittaker functions of
`P(ρ a) v` vanish at `diag(t₀, …, tₙ)` if `ord tᵣ - ord tᵣ₊₁` is large, uniformly in the Whittaker
functional. -/
theorem exists_monic_forall_exists_whittakerMap_aeval_minusculeDiag_eq_zero
    {k : Type*} [Field k] [Module k V]
    (ρ : Representation k (GL (Fin (n + 1)) F) V) [IsAdmissible ρ]
    [Module.Finite k[GL (Fin (n + 1)) F] ρ.asModule] (hk : (Nat.card 𝓀[F] : k) ≠ 0) (π : Fˣ)
    (r : Fin (n + 1)) :
    ∃ P : Polynomial k, P.Monic ∧ ∀ v (ψ : AddChar F kˣ), ∃ c : ℤ, ∀ (ℓ : ρ.whittakerFunctionals ψ)
      (t : Fin (n + 1) → Fˣ),
      (∀ i : Fin n, i.castSucc = r → c + (normalizedValuation F (t i.succ)).toAdd ≤
        (normalizedValuation F (t i.castSucc)).toAdd) →
      (whittakerMap ℓ (Polynomial.aeval
        (ρ (HeckeRing.GLn.minusculeDiag π (n + 1) (r + 1))) P v)).val
          (GeneralLinearGroup.diagonal t) = 0 := by
  let b : Fin (n + 1) → Bool := fun i ↦ decide (r < i)
  have hb : HeckeRing.GLn.minusculeDiag π (n + 1) (r + 1) =
      (BlockTriangularGroup.blockScalar b (fun x ↦ if x then 1 else π) : GL (Fin (n + 1)) F) := by
    rw [HeckeRing.GLn.minusculeDiag_def, BlockTriangularGroup.coe_blockScalar]
    congr 1
    ext i
    have : (i : ℕ) < r + 1 ↔ ¬ r < i := by rw [not_lt, Fin.le_def, Nat.lt_succ_iff]
    simp only [b, this, decide_eq_true_eq, ite_not]
  let z : leviSubgroup b F := ⟨HeckeRing.GLn.minusculeDiag π (n + 1) (r + 1), by
    rw [HeckeRing.GLn.minusculeDiag_def]
    exact diagGL_mem_leviSubgroup b _⟩
  have hz : z ∈ Subgroup.center (leviSubgroup b F) := Subgroup.mem_center_iff.2 fun g ↦
    Subtype.ext <| by
      simpa only [z, hb, Subgroup.coe_mul] using
        (BlockTriangularGroup.commute_blockScalar _ g.property).eq.symm
  obtain ⟨P, hP, h⟩ := IsAdmissible.exists_monic_aeval_mem_coinvariantsKer (ρ := ρ)
    (GeneralLinear.hasCofinalUnitProOrder F _ (isUnit_iff_ne_zero.2 hk)) b hz
  exact ⟨P, hP, fun v _ ↦
    exists_forall_whittakerMap_diagonal_eq_zero_of_mem_coinvariantsKer (h v)⟩

end Representation
