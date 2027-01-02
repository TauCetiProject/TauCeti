/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Langlands.LHom.ExteriorPower.Basic
public import TauCeti.RepresentationTheory.Langlands.LHom.SymmetricPower.Basic
public import TauCeti.RepresentationTheory.Langlands.LHom.WeakLift.Product.Decomposition
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Scalar
import TauCeti.LinearAlgebra.SymmetricPower.ClebschGordan

/-!
# Symmetric power lifts as constituents of tensor products and exterior squares

Let `F` be the fraction field of a Dedekind domain with finite residue fields, for example a number
field, and let `ρ` be a representation of `GL₂(𝔸ᶠ)` with central character `ω`. Suppose that there
are Frobenius elements at almost all places. We write `⊞` for isobaric sums, which enter only
through their Satake parameters at almost all places, that is, as weak lifts along direct sums.

* If `π₀` and `π₁` are weak symmetric power lifts of `ρ` of degrees `a` and `b` and `T` is a weak
  lift of the two along the tensor product, then the isobaric sum of the
  `Sym^(a + b - 2 j) ρ ⊗ ω ^ j` for `j ≤ min a b` has the Satake parameters of `T` at almost all
  places. For `a = 1` and `b = 2` this is `ρ ⊠ Sym² ρ = Sym³ ρ ⊞ (ρ ⊗ ω)`, from which Kim and
  Shahidi obtain the symmetric cube.
* If `S` is a weak symmetric power lift of `ρ` of degree `k` and `L` is a weak exterior square lift
  of `S`, then the isobaric sum of the `Sym^(2 (k - 1 - 2 i)) ρ ⊗ ω ^ (2 i + 1)` for `2 i < k` has
  the Satake parameters of `L` at almost all places. For `k = 3` this is
  `Λ² (Sym³ ρ) = (Sym⁴ ρ ⊗ ω) ⊞ ω ^ 3`, from which Kim obtains the symmetric fourth power.

We state both as criteria for one constituent: if the other constituents are known to be weak
symmetric power lifts, then a representation is the missing one exactly if the isobaric sum has the
right Satake parameters. The existence of automorphic representations `T` and `L`, and the
decomposition of them into isobaric sums, are theorems of Kim and Shahidi that are not proved here.

## Main results

* `TauCeti.Langlands.LHom.charpoly_kroneckerPi_comp_pi_symmetricPowerFinTwo`,
  `TauCeti.Langlands.LHom.charpoly_exteriorPower_comp_symmetricPowerFinTwo`: the decompositions of
  `Sym^a ⊗ Sym^b` and `Λ² (Sym^k)` for the matrix parts of the L-homomorphisms, at the level of
  characteristic polynomials.
* `TauCeti.Langlands.LHom.isWeakLift_symmetricPowerFinTwo_iff_of_kroneckerPi`: constituents of
  tensor products.
* `TauCeti.Langlands.LHom.isWeakLift_symmetricPowerFinTwo_iff_of_exteriorPower`: constituents of
  exterior squares.

## References

* H. H. Kim, F. Shahidi, *Functorial products for GL₂ × GL₃ and the symmetric cube for GL₂*,
  Ann. of Math. 155 (2002).
* H. H. Kim, *Functoriality for the exterior square of GL₄ and the symmetric fourth of GL₂*,
  J. Amer. Math. Soc. 16 (2003).
-/

public section

open Filter IsDedekindDomain Matrix Representation

namespace TauCeti.Langlands.LHom

/-! ### Characteristic polynomials -/

section Charpoly

universe u

variable {E : Type u} [CommRing E] [TopologicalSpace E] [IsTopologicalRing E]
  {W : Type*} [Group W] [TopologicalSpace W] {m : ℕ}

/-- The characteristic polynomial of `det t ^ c • Sym^k t`, as a matrix part. -/
private theorem charpoly_scalar_mul_symmetricPowerFinTwo (t : GL (Fin 2) E) (w : W) (c k : ℕ) :
    (GeneralLinearGroup.scalar (Fin (k + 1)) (GeneralLinearGroup.det t ^ (c : ℤ)) *
      (symmetricPowerFinTwo E W k).generalLinearHom (t, w)).val.charpoly =
        (t.val.det ^ c • t.val.symmetricPower k).charpoly := by
  rw [GeneralLinearGroup.coe_scalar_mul, coe_generalLinearHom_symmetricPower_apply,
    ← coe_reindexLinearEquiv E E, ← map_smul, coe_reindexLinearEquiv, charpoly_reindex,
    zpow_natCast, Units.val_pow_eq_pow_val, GeneralLinearGroup.val_det_apply]

/-- **The Clebsch–Gordan rule**: the tensor product of `Sym^(k 0)` and `Sym^(k 1)` on `GL₂` has the
characteristic polynomials of the direct sum of the `det ^ j ⊗ Sym^(k 0 + k 1 - 2 j)` for
`0 ≤ j ≤ min (k 0) (k 1)`. -/
theorem charpoly_kroneckerPi_comp_pi_symmetricPowerFinTwo (k : Fin 2 → ℕ)
    (e : (∀ i, Fin (k i + 1)) ≃ Fin m) (t : GL (Fin 2) E) (w : W) :
    (((kroneckerPi E W e).comp (pi fun i ↦ symmetricPowerFinTwo E W (k i))).generalLinearHom
      (t, w)).val.charpoly =
        ∏ j : Fin (min (k 0) (k 1) + 1),
          (GeneralLinearGroup.scalar (Fin (k 0 + k 1 - 2 * j + 1))
              (GeneralLinearGroup.det t ^ ((j : ℕ) : ℤ)) *
            (symmetricPowerFinTwo E W (k 0 + k 1 - 2 * j)).generalLinearHom
              (t, w)).val.charpoly := by
  simp only [charpoly_scalar_mul_symmetricPowerFinTwo]
  rw [← Finset.prod_range fun j ↦
      (t.val.det ^ j • t.val.symmetricPower (k 0 + k 1 - 2 * j)).charpoly,
    ← charpoly_symmetricPower_kronecker_symmetricPower, generalLinearHom_comp_pi_apply,
    piGeneralLinearHom_kroneckerPi_apply, Equiv.coe_reindexGL, ← reindex_apply, charpoly_reindex,
    GeneralLinearGroup.coe_kroneckerPiHom, ← charpoly_reindex (piFinTwoEquiv _),
    reindex_kroneckerPi_finTwo, coe_generalLinearHom_symmetricPower_apply,
    coe_generalLinearHom_symmetricPower_apply, kroneckerMap_reindex, charpoly_reindex]

/-- **The exterior square of a symmetric power** `Sym^k` of `GL₂` has the characteristic polynomials
of the direct sum of the `det ^ (2 i + 1) ⊗ Sym^(2 (k - 1 - 2 i))` for `2 i < k`. -/
theorem charpoly_exteriorPower_comp_symmetricPowerFinTwo {k : ℕ}
    (e : Set.powersetCard (Fin (k + 1)) 2 ≃ Fin m) (t : GL (Fin 2) E) (w : W) :
    (((exteriorPower E W e).comp (symmetricPowerFinTwo E W k)).generalLinearHom
      (t, w)).val.charpoly =
        ∏ i : Fin ((k + 1) / 2),
          (GeneralLinearGroup.scalar (Fin (2 * (k - 1 - 2 * i) + 1))
              (GeneralLinearGroup.det t ^ ((2 * i + 1 : ℕ) : ℤ)) *
            (symmetricPowerFinTwo E W (2 * (k - 1 - 2 * i))).generalLinearHom
              (t, w)).val.charpoly := by
  simp only [charpoly_scalar_mul_symmetricPowerFinTwo]
  rw [← Finset.prod_range fun i ↦
      (t.val.det ^ (2 * i + 1) • t.val.symmetricPower (2 * (k - 1 - 2 * i))).charpoly,
    ← charpoly_compound_two_symmetricPower, generalLinearHom_comp_apply,
    coe_generalLinearHom_exteriorPower_apply, charpoly_reindex,
    coe_generalLinearHom_symmetricPower_apply]

end Charpoly

/-! ### Constituents -/

variable {O F : Type*} [CommRing O] [IsDedekindDomain O] [Ring.HasFiniteQuotients O] [Field F]
  [Algebra O F] [IsFractionRing O F] {m : ℕ} {W : Type*} [Group W] [TopologicalSpace W]
  {U V' : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V'] [Module ℂ V']
  {Φ : HeightOneSpectrum O → Set W} {ρ : Representation ℂ (GL (Fin 2) (FiniteAdeleRing O F)) U}
  {ω : (FiniteAdeleRing O F)ˣ →* ℂˣ} {P : Representation ℂ (GL (Fin m) (FiniteAdeleRing O F)) V'}

/-- **Symmetric power lifts as constituents of tensor products.** Let `ρ` have central character
`ω`, let `π i` be weak lifts of `ρ` along `Sym^(k i)` for `i = 0, 1`, and let `P` be a weak lift of
`π 0` and `π 1` along the tensor product. Suppose that there are Frobenius elements at almost all
places. Let `Q j`, for `j ≤ min (k 0) (k 1)`, be representations that are weak lifts of `ρ` along
`Sym^(k 0 + k 1 - 2 j)` for all `j ≠ j₀`. Then `Q j₀` is one as well exactly if `P` has, at almost
all places, the Satake parameters of the isobaric sum of the `Q j ⊗ ω ^ j`.

For `k 0 = 1`, `k 1 = 2` and `j₀ = 0` this characterizes the symmetric cube lifts `Q 0` of `ρ`, with
`Q 1 = ρ`. -/
theorem isWeakLift_symmetricPowerFinTwo_iff_of_kroneckerPi {k : Fin 2 → ℕ}
    {V : Fin 2 → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    {π : ∀ i, Representation ℂ (GL (Fin (k i + 1)) (FiniteAdeleRing O F)) (V i)}
    {V'' : Fin (min (k 0) (k 1) + 1) → Type*} [∀ j, AddCommGroup (V'' j)] [∀ j, Module ℂ (V'' j)]
    {Q : ∀ j : Fin (min (k 0) (k 1) + 1),
      Representation ℂ (GL (Fin (k 0 + k 1 - 2 * j + 1)) (FiniteAdeleRing O F)) (V'' j)}
    {e : (∀ i, Fin (k i + 1)) ≃ Fin m}
    {e' : (Σ j : Fin (min (k 0) (k 1) + 1), Fin (k 0 + k 1 - 2 * j + 1)) ≃ Fin m}
    (hω : ∀ z x, ρ (GeneralLinearGroup.scalar (Fin 2) z) x = (ω z : ℂ) • x)
    (hΦ : ∀ᶠ v in cofinite, (Φ v).Nonempty)
    (hπ : ∀ i, (symmetricPowerFinTwo ℂ W (k i)).IsWeakLift Φ ρ (π i))
    (hP : (kroneckerPi ℂ W e).IsPiWeakLift Φ π P) {j₀ : Fin (min (k 0) (k 1) + 1)}
    (hQ : ∀ j ≠ j₀, (symmetricPowerFinTwo ℂ W (k 0 + k 1 - 2 * j)).IsWeakLift Φ ρ (Q j)) :
    (symmetricPowerFinTwo ℂ W (k 0 + k 1 - 2 * j₀)).IsWeakLift Φ ρ (Q j₀) ↔
      (blockDiagonal ℂ W e').IsPiWeakLift Φ
        (fun j ↦ charTwist ((ω ^ ((j : ℕ) : ℤ)).comp GeneralLinearGroup.det) (Q j)) P :=
  isWeakLift_iff_isPiWeakLift_blockDiagonal
    (φ := fun j : Fin (min (k 0) (k 1) + 1) ↦ symmetricPowerFinTwo ℂ W (k 0 + k 1 - 2 * j))
    (isAdmissible_symmetricPower _)
    (charpoly_kroneckerPi_comp_pi_symmetricPowerFinTwo k e) hω hΦ
    (hP.comp_pi hπ (isWeakLift_iff_forall.1 (hπ 0)).1) hQ

/-- **Symmetric power lifts as constituents of exterior squares.** Let `ρ` have central character
`ω`, let `S` be a weak lift of `ρ` along `Sym^k`, and let `P` be a weak exterior square lift of `S`.
Suppose that there are Frobenius elements at almost all places. Let `Q i`, for `2 i < k`, be
representations that are weak lifts of `ρ` along `Sym^(2 (k - 1 - 2 i))` for all `i ≠ i₀`. Then
`Q i₀` is one as well exactly if `P` has, at almost all places, the Satake parameters of the
isobaric sum of the `Q i ⊗ ω ^ (2 i + 1)`.

For `k = 3` and `i₀ = 0` this characterizes the symmetric fourth power lifts `Q 0` of `ρ`, with the
trivial character of `GL₁` as `Q 1`; that this is a lift of degree `0` is
`TauCeti.Langlands.LHom.isWeakLift_symmetricPower_zero_iff`. -/
theorem isWeakLift_symmetricPowerFinTwo_iff_of_exteriorPower {k : ℕ}
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    {S : Representation ℂ (GL (Fin (k + 1)) (FiniteAdeleRing O F)) V}
    {V'' : Fin ((k + 1) / 2) → Type*} [∀ i, AddCommGroup (V'' i)] [∀ i, Module ℂ (V'' i)]
    {Q : ∀ i : Fin ((k + 1) / 2),
      Representation ℂ (GL (Fin (2 * (k - 1 - 2 * i) + 1)) (FiniteAdeleRing O F)) (V'' i)}
    {e : Set.powersetCard (Fin (k + 1)) 2 ≃ Fin m}
    {e' : (Σ i : Fin ((k + 1) / 2), Fin (2 * (k - 1 - 2 * i) + 1)) ≃ Fin m}
    (hω : ∀ z x, ρ (GeneralLinearGroup.scalar (Fin 2) z) x = (ω z : ℂ) • x)
    (hΦ : ∀ᶠ v in cofinite, (Φ v).Nonempty)
    (hS : (symmetricPowerFinTwo ℂ W k).IsWeakLift Φ ρ S)
    (hP : (exteriorPower ℂ W e).IsWeakLift Φ S P) {i₀ : Fin ((k + 1) / 2)}
    (hQ : ∀ i ≠ i₀, (symmetricPowerFinTwo ℂ W (2 * (k - 1 - 2 * i))).IsWeakLift Φ ρ (Q i)) :
    (symmetricPowerFinTwo ℂ W (2 * (k - 1 - 2 * i₀))).IsWeakLift Φ ρ (Q i₀) ↔
      (blockDiagonal ℂ W e').IsPiWeakLift Φ
        (fun i ↦ charTwist ((ω ^ ((2 * i + 1 : ℕ) : ℤ)).comp GeneralLinearGroup.det) (Q i)) P :=
  isWeakLift_iff_isPiWeakLift_blockDiagonal
    (φ := fun i : Fin ((k + 1) / 2) ↦ symmetricPowerFinTwo ℂ W (2 * (k - 1 - 2 * i)))
    (isAdmissible_symmetricPower _)
    (charpoly_exteriorPower_comp_symmetricPowerFinTwo e) hω hΦ (hP.comp hS) hQ

end TauCeti.Langlands.LHom
