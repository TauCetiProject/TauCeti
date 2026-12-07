/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import TauCeti.RingTheory.CohenMacaulay.Big
import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
import TauCeti.Algebra.Category.ModuleCat.Monoidal.ProjectiveDimension
import TauCeti.RingTheory.CohenMacaulay.Height
import TauCeti.RingTheory.Regular.Tor
import TauCeti.RingTheory.RegularLocalRing.CohenMacaulay
import TauCeti.RingTheory.RegularLocalRing.ProjectiveDimension

/-!
# Balanced big Cohen–Macaulay modules over a regular local ring are faithfully flat

Let `(A, 𝔪)` be a regular local ring and `C` a balanced big Cohen–Macaulay `A`-module: `C ≠ 𝔪 C`
and every system of parameters of `A` is weakly regular on `C`. No finiteness is assumed on `C`.
Then `C` is faithfully flat over `A` (`Module.IsBalancedBigCohenMacaulay.faithfullyFlat`). In
particular a balanced big Cohen–Macaulay `A`-algebra is a faithfully flat `A`-algebra, which is
what makes such algebras dominate the finite extensions of `A` faithfully flatly.

Flatness uses only the weak regularity of systems of parameters
(`TauCeti.IsRegularLocalRing.flat_of_forall_isWeaklyRegular`). Over a regular local ring of
dimension `d` every module has projective dimension at most `d`, so `Torᵢ^A(M, C) = 0` for
`i > d`. We show `Torᵢ^A(M, C) = 0` for every `i > 0` and every finite `M` by descending induction
on `i`. A prime filtration reduces to `M = A ⧸ 𝔭` for a prime `𝔭`. As `A` is Cohen–Macaulay, `𝔭`
is associated to `N = A ⧸ (x₁, …, x_h)` for an `A`-regular sequence `x₁, …, x_h` in `𝔭`, which
extends to a system of parameters of `A` and so is weakly regular on `C`. Hence
`Torᵢ^A(N, C) = 0` for `i > 0`. The sequence `0 → A ⧸ 𝔭 → N → N ⧸ (A ⧸ 𝔭) → 0` gives
`Torᵢ^A(A ⧸ 𝔭, C) = 0` from `Torᵢ₊₁^A(N ⧸ (A ⧸ 𝔭), C) = 0`, the induction hypothesis. Finally
`Tor₁^A(A ⧸ I, C) = 0` for every ideal `I` is flatness. Mathlib's `Tor` needs `A` and `C` in one
universe, so a module in another universe is first lifted, together with `A`, to a common one.

The condition `C ≠ 𝔪 C` is what makes `C` faithfully flat: over a discrete valuation ring `A` with
fraction field `K`, the module `K` is flat and the uniformizer is regular on it, but `K = 𝔪 K`.

## Main results

* `TauCeti.IsRegularLocalRing.flat_of_forall_isWeaklyRegular`: a module over a regular local ring
  on which every system of parameters is weakly regular is flat.
* `Module.IsBalancedBigCohenMacaulay.flat`: a balanced big Cohen–Macaulay module over a regular
  local ring is flat.
* `Module.IsBalancedBigCohenMacaulay.faithfullyFlat`: it is faithfully flat.

## References

* Y. André, *La conjecture du facteur direct*, Publ. Math. IHÉS 127 (2018), Remarque 4.2.1 and
  its footnote 7.
* M. Hochster and C. Huneke, *Applications of the existence of big Cohen–Macaulay algebras*,
  Adv. Math. 113 (1995), §1.2 (d).
-/

public section

universe u v

open CategoryTheory Limits IsLocalRing Ideal RingTheory.Sequence ModuleCat
open scoped TensorProduct

namespace TauCeti.IsRegularLocalRing

variable {A : Type u} [CommRing A] [IsRegularLocalRing A]

/-- `Torᵢ₊₁^A(A ⧸ (x₁, …, xₖ), C)` vanishes for an `A`-regular sequence `x₁, …, xₖ`: it extends
to a system of parameters, so it is weakly regular on `C`. -/
private theorem isZero_Tor_succ_quotient_ofList {C : ModuleCat.{u} A}
    (hC : ∀ xs : List A, IsSystemOfParameters A xs → IsWeaklyRegular C xs) {rs : List A}
    (hrs : IsRegular A rs) (n : ℕ) :
    IsZero (((Tor (ModuleCat.{u} A) (n + 1)).obj
      (of A (A ⧸ ofList rs • (⊤ : Submodule A A)))).obj C) := by
  obtain ⟨zs, hzs⟩ := hrs.exists_isSystemOfParameters_append
  have hC' : IsWeaklyRegular C rs := ((isWeaklyRegular_append_iff C rs zs).1 (hC _ hzs)).1
  exact isZero_Tor_succ_quotient_ofList_smul_top (X := of A A) hrs.toIsWeaklyRegular
    ((TensorProduct.lid A C).isWeaklyRegular_congr rs |>.2 hC')
    (fun n ↦ isZero_Tor_succ_of_flat (of A A) C n) n

/-- The descending step for a prime cyclic module: if `Torₙ₊₂^A(X, C)` vanishes for every finite
`X`, then `Torₙ₊₁^A(A ⧸ 𝔭, C)` vanishes. -/
private theorem isZero_Tor_succ_quotient_prime {C : ModuleCat.{u} A}
    (hC : ∀ xs : List A, IsSystemOfParameters A xs → IsWeaklyRegular C xs) (n : ℕ)
    (h : ∀ X : ModuleCat.{u} A, Module.Finite A X →
      IsZero (((Tor (ModuleCat.{u} A) (n + 2)).obj X).obj C))
    (p : Ideal A) [p.IsPrime] :
    IsZero (((Tor (ModuleCat.{u} A) (n + 1)).obj (of A (A ⧸ p))).obj C) := by
  obtain ⟨rs, hrs, -, -, hp⟩ := (isCohenMacaulay (R := A)).exists_isRegular_isAssociatedPrime p
  -- `A ⧸ p` embeds into `N = A ⧸ (x₁, …, x_h)`; use `0 → A ⧸ p → N → N ⧸ (A ⧸ p) → 0`.
  obtain ⟨-, φ, hφ⟩ := (isAssociatedPrime_iff_exists_injective_linearMap _ _).1 hp
  have hS := ModuleCat.shortComplex_shortExact
    (ModuleCat.shortComplexOfCompEqZero _ _ φ.exact_map_mkQ_range.linearMap_comp_eq_zero)
    φ.exact_map_mkQ_range hφ (Submodule.mkQ_surjective _)
  exact hS.isZero_Tor_X₁ C (h _ inferInstance) (isZero_Tor_succ_quotient_ofList hC hrs n)

/-- The descending step for all finite modules, by a prime filtration. -/
private theorem isZero_Tor_succ_of_finite {C : ModuleCat.{u} A}
    (hC : ∀ xs : List A, IsSystemOfParameters A xs → IsWeaklyRegular C xs) (n : ℕ)
    (h : ∀ X : ModuleCat.{u} A, Module.Finite A X →
      IsZero (((Tor (ModuleCat.{u} A) (n + 2)).obj X).obj C))
    (M : Type u) [AddCommGroup M] [Module A M] [Module.Finite A M] :
    IsZero (((Tor (ModuleCat.{u} A) (n + 1)).obj (of A M)).obj C) := by
  induction ‹Module.Finite A M› using IsNoetherianRing.induction_on_isQuotientEquivQuotientPrime
    with
  | subsingleton N => exact isZero_Tor_succ_of_flat (of A N) C n
  | quotient N p e =>
    exact (isZero_Tor_succ_quotient_prime hC n h p.asIdeal).of_iso
      (((Tor _ (n + 1)).mapIso e.toModuleIso).app C)
  | exact N₁ N₂ N₃ f g hf hg hfg h₁ h₃ =>
    exact (ModuleCat.shortComplex_shortExact (ModuleCat.shortComplexOfCompEqZero f g
      hfg.linearMap_comp_eq_zero) hfg hf hg).isZero_Tor_X₂ C h₁ h₃

/-- `Torᵢ₊₁^A(X, C)` vanishes for every finite `X`, by descending induction on `i` starting above
the global dimension of `A`. -/
private theorem isZero_Tor_succ {C : ModuleCat.{u} A}
    (hC : ∀ xs : List A, IsSystemOfParameters A xs → IsWeaklyRegular C xs)
    (n : ℕ) (X : ModuleCat.{u} A) [Module.Finite A X] :
    IsZero (((Tor (ModuleCat.{u} A) (n + 1)).obj X).obj C) := by
  set d := (maximalIdeal A).spanFinrank
  suffices ∀ m n, d ≤ n + m → ∀ X : ModuleCat.{u} A, Module.Finite A X →
      IsZero (((Tor (ModuleCat.{u} A) (n + 1)).obj X).obj C) from
    this d n (by omega) X inferInstance
  intro m
  induction m with
  | zero =>
    intro n hn X _
    exact isZero_Tor_of_hasProjectiveDimensionLE X C
      (hasProjectiveDimensionLE_spanFinrank_maximalIdeal _) (by omega)
  | succ m ih =>
    intro n hn X _
    exact isZero_Tor_succ_of_finite hC n (ih (n + 1) (by omega)) X

/-- The case of `flat_of_forall_isWeaklyRegular` where `C` lies in the universe of `A`: then
`Tor₁^A(A ⧸ I, C) = 0` for every ideal `I`. -/
private theorem flat_of_forall_isWeaklyRegular_of_univ (C : Type u) [AddCommGroup C] [Module A C]
    (hC : ∀ xs : List A, IsSystemOfParameters A xs → IsWeaklyRegular C xs) : Module.Flat A C := by
  refine Module.Flat.iff_rTensor_injective'.2 fun I ↦ ?_
  have hS := ModuleCat.shortComplex_shortExact
    (ModuleCat.shortComplexOfCompEqZero _ _ (LinearMap.exact_subtype_mkQ I).linearMap_comp_eq_zero)
    (LinearMap.exact_subtype_mkQ I) I.injective_subtype (Submodule.mkQ_surjective _)
  exact hS.rTensor_injective_of_isZero_Tor_one (of A C)
    (isZero_Tor_succ (C := of A C) hC 0 (of A (A ⧸ I)))

/-- **Modules on which every system of parameters is weakly regular are flat.** Let `A` be a
regular local ring and `C` an `A`-module, not necessarily finite, on which every system of
parameters of `A` is weakly regular. Then `C` is flat over `A`. -/
theorem flat_of_forall_isWeaklyRegular (C : Type v) [AddCommGroup C] [Module A C]
    (hC : ∀ xs : List A, IsSystemOfParameters A xs → IsWeaklyRegular C xs) : Module.Flat A C := by
  -- Lift `A` and `C` to the common universe `max u v`, where `Tor` is available.
  let e : ULift.{v} A ≃+* A := ULift.ringEquiv
  have : IsRegularLocalRing (ULift.{v} A) := .of_ringEquiv e.symm
  have hC' : ∀ xs : List (ULift.{v} A), IsSystemOfParameters (ULift.{v} A) xs →
      IsWeaklyRegular (ULift.{u} C) xs := fun xs hxs ↦
    -- `ULift C` is a `ULift A`-module through `ULift.smul_down` and `ULift.smul_def`; what remains
    -- holds because `e` is `ULift.down` and `AddEquiv.ulift.symm` is `ULift.up` by definition.
    (AddEquiv.isWeaklyRegular_congr (e := AddEquiv.ulift.symm) (as := xs.map e) (bs := xs)
      (List.forall₂_map_left_iff.2 (List.forall₂_same.2 fun _ _ _ ↦
        ULift.ext (by rw [ULift.smul_down, ULift.smul_def]; rfl)))).1
      (hC _ (hxs.map_ringEquiv e))
  have := flat_of_forall_isWeaklyRegular_of_univ (ULift.{u} C) hC'
  have : Module.Flat A (ULift.{u} C) := Module.Flat.trans A (ULift.{v} A) (ULift.{u} C)
  exact (Module.Flat.equiv_iff ULift.moduleEquiv).1 this

end TauCeti.IsRegularLocalRing

namespace Module.IsBalancedBigCohenMacaulay

variable {A : Type u} [CommRing A] [IsRegularLocalRing A] {C : Type v} [AddCommGroup C]
  [Module A C]

/-- **Balanced big Cohen–Macaulay modules over a regular local ring are flat.** The module need not
be finite. -/
theorem flat (hC : IsBalancedBigCohenMacaulay A C) : Module.Flat A C :=
  TauCeti.IsRegularLocalRing.flat_of_forall_isWeaklyRegular C hC.isWeaklyRegular

/-- **Balanced big Cohen–Macaulay modules over a regular local ring are faithfully flat.** André,
Remarque 4.2.1. In particular a balanced big Cohen–Macaulay `A`-algebra is faithfully flat over
`A`. -/
theorem faithfullyFlat (hC : IsBalancedBigCohenMacaulay A C) : Module.FaithfullyFlat A C :=
  (Module.FaithfullyFlat.iff_flat_and_proper_ideal A C).2 ⟨hC.flat, fun _ hI h ↦
    hC.top_ne_smul (top_le_iff.1 (h.ge.trans (Submodule.smul_mono_left (le_maximalIdeal hI)))).symm⟩

end Module.IsBalancedBigCohenMacaulay
