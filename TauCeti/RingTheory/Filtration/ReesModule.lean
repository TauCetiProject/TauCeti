/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import TauCeti.Algebra.Polynomial.Module.Basic
public import TauCeti.RingTheory.Filtration.AssociatedGraded
public import TauCeti.RingTheory.ReesAlgebra.AssociatedGraded

/-!
# Rees modules: coefficients, functoriality and the associated graded module

Let `I` be an ideal of a commutative ring `R` and `F` an `I`-filtration of an `R`-module `M`. Its
Rees module `⨁ₙ F.N n tⁿ` is Mathlib's `F.submodule`, a module over the Rees algebra `R[It]`
inside the polynomial module `M[t]`.

This file sets up the coordinates of the Rees module: its coefficient maps to `F.N n`, the
monomials `m tⁿ` with `m ∈ F.N n`, the decomposition of a Rees polynomial into monomials and the
product rule for them. It also constructs the `R[It]`-linear map of Rees modules induced by a linear
map compatible with the filtrations, and describes membership in the Rees module of an adic
filtration. The grading of the Rees module over `R[It]` is built on these coordinates in
`TauCeti.RingTheory.Filtration.ReesModule.GradedModule`.

The file also compares the Rees module with the associated graded module. The *symbol map*
sends a Rees polynomial `∑ mₙ tⁿ`, with `mₙ ∈ F.N n`, to the family of classes
`[mₙ] ∈ F.N n ⧸ F.N (n + 1)` in the associated graded module `gr_F M`
(`Ideal.Filtration.AssociatedGraded`). It is surjective, it vanishes exactly on the
Rees polynomials whose `n`-th coefficient lies in `F.N (n + 1)` for every `n`, and it is
semilinear over the symbol map `R[It] → gr_I R` of the Rees algebra.

For the `I`-adic filtration `Iⁿ N` of a submodule `N` (in particular `Iⁿ M`), the kernel is
`I · R_I(N)`, the action of the degree-zero part `I` of the Rees algebra. Hence the *Rees module
quotient* `R_I(N) ⧸ I R_I(N)`, a module over the Rees quotient `R[It] ⧸ I R[It]`, is identified
with the associated graded module `⨁ₙ Iⁿ N ⧸ Iⁿ⁺¹ N`, compatibly with the identification of
`R[It] ⧸ I R[It]` with `gr_I R` (`Ideal.ReesQuotient.equivAssociatedGraded`). This is the module
counterpart of that identification. Transporting the direct-sum coordinates gives the degree-`n`
class of an element of `Iⁿ N`, the coefficient maps and inclusions of the quotient, and the product
rule. Transporting generation in degree zero and finiteness of `gr_I(N)` along the isomorphism,
the quotient is generated over `R[It] ⧸ I R[It]` by the classes of constants, and it is a finite
module when `N` is finitely generated.

## Main definitions

* `Ideal.Filtration.submoduleCoeff F n` and `Ideal.Filtration.submoduleSingle F n`: the degree-`n`
  coefficient `R_F(M) → F.N n` and the monomial map `F.N n → R_F(M)`, `m ↦ m tⁿ`.
* `Ideal.Filtration.submoduleMap F G f hf`: the `R[It]`-linear map of Rees modules induced by a
  linear map `f : M → N` sending each `F.N n` into `G.N n`, applying `f` coefficientwise.
* `Ideal.Filtration.toAssociatedGraded F`: the symbol map `R_F(M) → gr_F M`.
* `Ideal.ReesModuleQuotient I N`: the quotient `R_I(N) ⧸ I R_I(N)` of the Rees module of the
  `I`-adic filtration of `N`, a module over `Ideal.ReesQuotient I`.
* `Ideal.ReesModuleQuotient.mk I N n`: the class `x ↦ [x tⁿ]` of an element of `Iⁿ N` in
  degree `n`.
* `Ideal.ReesModuleQuotient.equivAssociatedGraded I N`: the isomorphism
  `R_I(N) ⧸ I R_I(N) ≃ ⨁ₙ Iⁿ N ⧸ Iⁿ⁺¹ N`.
* `Ideal.ReesModuleQuotient.equivAssociatedGradedₛₗ I N`: the same isomorphism, semilinear along
  `R[It] ⧸ I R[It] ≃ gr_I R`.
* `Ideal.ReesModuleQuotient.coeff I N n` and `Ideal.ReesModuleQuotient.of I N n`: the degree-`n`
  coefficient map to `Iⁿ N ⧸ Iⁿ⁺¹ N` and the degree-`n` inclusion from it.

## Main results

* `Ideal.Filtration.coeff_mem`, `Ideal.Filtration.single_mem_submodule`,
  `Ideal.Filtration.single_mem_submodule_iff`,
  `Ideal.Filtration.submodule_induction_on`, `Ideal.Filtration.sum_single_coeff` and
  `Ideal.Filtration.sum_single_coeff_restrictScalars`: the coefficients of a Rees polynomial lie
  in the filtration, a monomial `m tⁿ` lies in the Rees module exactly when `m ∈ F.N n`, these
  monomials generate it additively, and every Rees polynomial is the sum of its monomials, on
  either carrier.
* `Ideal.Filtration.submodule_ext`: elements of the Rees module are determined by their
  coefficients.
* `Ideal.Filtration.monomialLinear_smul_submoduleSingle`: the product rule
  `a tⁱ • m tʲ = (a • m) tⁱ⁺ʲ` for monomials.
* `Ideal.Filtration.submoduleSingle_injective`: the monomial map `m ↦ m tⁿ` is injective.
* `Ideal.Filtration.submoduleMap_id` and `Ideal.Filtration.submoduleMap_comp`: functoriality of the
  Rees module; for adic filtrations every linear map sending `N₁` into `N₂` induces a map of Rees
  modules (`Ideal.stableFiltration_N_le_comap`).
* `Ideal.stableFiltration_N_le_comap`: linear maps are compatible with adic filtrations.
* `Ideal.mem_submodule_stableFiltration_iff`, `Ideal.submodule_stableFiltration_top_top` and
  `Ideal.mem_submodule_stableFiltration_bot_iff`: membership in the Rees module of an adic
  filtration is coefficientwise; for `I = R` the Rees module of `M` is `M[t]`, and for `I = 0` it is
  concentrated in degree zero.
* `Ideal.Filtration.toAssociatedGraded_smul`: the symbol map is semilinear over the symbol map
  `reesAlgebra.toAssociatedGraded I` of the Rees algebra.
* `Ideal.Filtration.toAssociatedGraded_eq_zero_iff` and
  `Ideal.Filtration.toAssociatedGraded_surjective`: the symbol map is onto, and vanishes exactly
  when every coefficient lies one step deeper in the filtration.
* `Ideal.Filtration.ker_toAssociatedGraded_stableFiltration`: for the `I`-adic filtration, the
  kernel of the symbol map is `I R_I(N)`.
* `Ideal.ReesModuleQuotient.equivAssociatedGraded_smul`: the identification with `gr_I(N)`
  intertwines the actions of `R[It] ⧸ I R[It]` and of `gr_I R`.
* `Ideal.ReesModuleQuotient.quotientMk_eq_zero_iff`: a Rees polynomial has zero class exactly
  when its `n`-th coefficient lies in `Iⁿ⁺¹ N` for every `n`.
* `Ideal.ReesModuleQuotient.mk_eq_zero_iff`, `Ideal.ReesModuleQuotient.ker_mk` and
  `Ideal.ReesModuleQuotient.mk_smul_mk`: the class of `x ∈ Iⁿ N` in degree `n` vanishes exactly
  when `x ∈ Iⁿ⁺¹ N`, and classes multiply with degrees adding.
* `Ideal.ReesModuleQuotient.coeff_of_self`, `Ideal.ReesModuleQuotient.coeff_of_of_ne`,
  `Ideal.ReesModuleQuotient.ext_coeff` and `Ideal.ReesModuleQuotient.sum_of_coeff`: the
  coefficient maps retract the inclusions, kill the other degrees, detect equality and reconstruct
  every element.
* `Ideal.ReesModuleQuotient.sum_of_coeff_quotientMk`: reconstruction over the support of a Rees
  polynomial representative.
* `Ideal.ReesModuleQuotient.span_image_mk_zero_eq_top`,
  `Ideal.ReesModuleQuotient.span_range_mk_zero_eq_top` and
  `Ideal.ReesModuleQuotient.finite_of_fg`: the degree-zero classes of any generating set of `N`
  generate the quotient over `R[It] ⧸ I R[It]`, which is a finite module when `N` is finitely
  generated.

## Implementation notes

The coefficient and monomial maps are stated on the Rees module `F.submodule` itself. For the symbol
map and the quotient, the Rees module is used with its scalars restricted to `R`, as
`F.submodule.restrictScalars R`; the two are identified by `Submodule.restrictScalarsEquiv`. The
symbol map is `R`-linear, and on this carrier the additive group structure needed for quotients is
the one coming from `R`, while `R[It]` still acts. The isomorphism with the associated graded module
is built from its inverse, the sum of the degree inclusions, so that no additive group structure on
the direct sum `⨁ₙ Iⁿ N ⧸ Iⁿ⁺¹ N` is needed.
The semilinear version uses the `RingHomInvPair` instances of a ring equivalence
(`RingHomInvPair.of_ringEquiv`), which are local instances of this file, as elsewhere in Tau Ceti.
The coordinate API follows the ring case `Ideal.ReesQuotient` in
`TauCeti.RingTheory.ReesAlgebra.AssociatedGraded`.

## References

* The Stacks project, Algebra, Sections 10.58 and 10.59.
* M. F. Atiyah and I. G. Macdonald, *Introduction to Commutative Algebra*, Chapter 10, the
  graded module `G_a(M)`.
-/

public section

open Polynomial PolynomialModule

universe u v

variable {R : Type u} [CommRing R] {I : Ideal R} {M : Type v} [AddCommGroup M] [Module R M]

namespace Ideal.Filtration

variable (F : I.Filtration M)

variable {F} in
/-- The `n`-th coefficient of an element of the Rees module of `F` lies in `F.N n`. -/
theorem coeff_mem (f : F.submodule.restrictScalars R) (n : ℕ) :
    (f : PolynomialModule R M).coeff n ∈ F.N n :=
  (F.mem_submodule _).mp ((Submodule.restrictScalars_mem _ _ _).mp f.property) n

variable {F} in
/-- The monomial `m tⁿ` lies in the Rees module of `F` when `m ∈ F.N n`. -/
theorem single_mem_submodule {n : ℕ} {m : M} (hm : m ∈ F.N n) : single R n m ∈ F.submodule :=
  (F.mem_submodule _).mpr (coeff_single_mem hm)

variable {F} in
/-- A monomial `m tⁿ` lies in the Rees module of `F` exactly when `m ∈ F.N n`. -/
-- High priority, so that it applies before the coefficientwise criterion `mem_submodule`.
@[simp high]
theorem single_mem_submodule_iff {n : ℕ} {m : M} : single R n m ∈ F.submodule ↔ m ∈ F.N n := by
  refine ⟨fun h ↦ ?_, single_mem_submodule⟩
  simpa [coeff_single] using (F.mem_submodule _).mp h n

/-- The degree-`n` coefficient of an element of the Rees module of `F`, as an `R`-linear map to
`F.N n`. -/
noncomputable def submoduleCoeff (n : ℕ) : F.submodule →ₗ[R] F.N n where
  toFun x := ⟨(x : PolynomialModule R M).coeff n, (F.mem_submodule _).mp x.property n⟩
  map_add' x y := Subtype.ext (by simp)
  map_smul' r x := Subtype.ext (by simp [coeff_smul])

variable {F} in
/-- The degree-`n` coefficient map takes the actual coefficient of degree `n`. -/
@[simp]
theorem coe_submoduleCoeff (n : ℕ) (x : F.submodule) :
    (F.submoduleCoeff n x : M) = (x : PolynomialModule R M).coeff n :=
  (rfl)

/-- The monomial `m tⁿ` of the Rees module of `F`, as an `R`-linear map of `m ∈ F.N n`. -/
noncomputable def submoduleSingle (n : ℕ) : F.N n →ₗ[R] F.submodule where
  toFun m := ⟨single R n m, single_mem_submodule m.property⟩
  map_add' m m' := Subtype.ext (single_add n (m : M) m')
  map_smul' r m := Subtype.ext (single_smul n r (m : M))

variable {F} in
/-- The monomial map sends `m` to the polynomial `m tⁿ`. -/
@[simp]
theorem coe_submoduleSingle (n : ℕ) (m : F.N n) :
    (F.submoduleSingle n m : PolynomialModule R M) = single R n (m : M) :=
  (rfl)

variable {F} in
/-- Two elements of the Rees module of `F` are equal when all their coefficients are. -/
@[ext]
theorem submodule_ext {x y : F.submodule} (h : ∀ n, F.submoduleCoeff n x = F.submoduleCoeff n y) :
    x = y :=
  Subtype.ext <| coeff_injective <| Finsupp.ext fun n ↦ congrArg Subtype.val (h n)

/-- The degree-`n` coefficient of `m tⁿ` is `m`. -/
@[simp]
theorem submoduleCoeff_submoduleSingle_self (n : ℕ) (m : F.N n) :
    F.submoduleCoeff n (F.submoduleSingle n m) = m :=
  Subtype.ext (by simp [coeff_single])

/-- The coefficients of `m tᵏ` away from degree `k` vanish. -/
@[simp]
theorem submoduleCoeff_submoduleSingle_of_ne {k n : ℕ} (h : k ≠ n) (m : F.N k) :
    F.submoduleCoeff n (F.submoduleSingle k m) = 0 :=
  Subtype.ext (by simp [coeff_single, h])

/-- The monomial map `m ↦ m tⁿ` is injective. -/
theorem submoduleSingle_injective (n : ℕ) : Function.Injective (F.submoduleSingle n) :=
  fun m m' h ↦ by simpa using congrArg (F.submoduleCoeff n) h

/-- **Product rule for monomials of the Rees module.** The Rees monomial `a tⁱ`, for `a ∈ Iⁱ`,
sends `m tʲ`, for `m ∈ F.N j`, to `(a • m) tⁱ⁺ʲ`. -/
@[simp]
theorem monomialLinear_smul_submoduleSingle {i j : ℕ} (a : ↥(I ^ i)) (m : F.N j) :
    reesAlgebra.monomialLinear I i a • F.submoduleSingle j m =
      F.submoduleSingle (i + j) ⟨(a : R) • (m : M), smul_mem_add a.property m.property⟩ :=
  Subtype.ext <| by
    rw [Submodule.coe_smul, Subalgebra.smul_def, reesAlgebra.coe_monomialLinear,
      coe_submoduleSingle, coe_submoduleSingle, monomial_smul_single]

variable {F} in
/-- Induction on the Rees module: a property holding for `0` and for every monomial `m tⁿ` with
`m ∈ F.N n`, and closed under addition, holds everywhere. -/
@[elab_as_elim]
theorem submodule_induction_on {motive : F.submodule.restrictScalars R → Prop}
    (f : F.submodule.restrictScalars R) (zero : motive 0)
    (single : ∀ (n : ℕ) (m : M) (hm : m ∈ F.N n), motive ⟨single R n m, single_mem_submodule hm⟩)
    (add : ∀ f g, motive f → motive g → motive (f + g)) : motive f := by
  obtain ⟨f, hf⟩ := f
  have hmem {g : PolynomialModule R M}
      (hg : g ∈ AddSubmonoid.closure (⋃ j, PolynomialModule.single R j '' (F.N j : Set M))) :
      g ∈ F.submodule.restrictScalars R := by
    rw [submodule_closure_single, Submodule.mem_toAddSubmonoid] at hg
    rwa [Submodule.restrictScalars_mem]
  have hf' : f ∈ AddSubmonoid.closure (⋃ j, PolynomialModule.single R j '' (F.N j : Set M)) := by
    rwa [submodule_closure_single, Submodule.mem_toAddSubmonoid, ← Submodule.restrictScalars_mem R]
  induction hf' using AddSubmonoid.closure_induction with
  | mem f hf' =>
    obtain ⟨n, m, hm, rfl⟩ : ∃ n, ∃ m ∈ F.N n, PolynomialModule.single R n m = f := by
      simpa using hf'
    exact single n m hm
  | zero => exact zero
  | add f g hf' hg' ihf ihg => exact add ⟨f, hmem hf'⟩ ⟨g, hmem hg'⟩ (ihf _) (ihg _)

variable {F} in
/-- A Rees polynomial is the sum of its monomials over its support. -/
theorem sum_single_coeff (x : F.submodule) :
    ∑ n ∈ (x : PolynomialModule R M).coeff.support, F.submoduleSingle n (F.submoduleCoeff n x) =
      x := by
  refine Subtype.ext ?_
  rw [Submodule.coe_sum]
  ext1
  rw [PolynomialModule.coeff_sum]
  simp_rw [coe_submoduleSingle, coe_submoduleCoeff, coeff_single]
  exact Finsupp.sum_single _

variable {F} in
/-- A Rees polynomial is the sum of its monomials over its support, in the Rees module with its
scalars restricted to `R`. This is `Ideal.Filtration.sum_single_coeff` on the carrier of the
symbol map and of the quotient. -/
theorem sum_single_coeff_restrictScalars (f : F.submodule.restrictScalars R) :
    ∑ n ∈ (f : PolynomialModule R M).coeff.support,
      (⟨single R n ((f : PolynomialModule R M).coeff n), single_mem_submodule (coeff_mem f n)⟩ :
        F.submodule.restrictScalars R) = f :=
  Subtype.ext <| by
    simpa only [Submodule.coe_sum, coe_submoduleSingle, coe_submoduleCoeff] using
      congrArg Subtype.val
        (sum_single_coeff (⟨f, (Submodule.restrictScalars_mem _ _ _).mp f.property⟩ : F.submodule))

section Map

variable {N P : Type*} [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]
variable {F} {G : I.Filtration N} {H : I.Filtration P}

variable (F G) in
/-- **Functoriality of the Rees module.** An `R`-linear map `f : M → N` sending each step
`F.N n` into `G.N n` induces the `R[It]`-linear map between the Rees modules applying `f` to
every coefficient. -/
noncomputable def submoduleMap (f : M →ₗ[R] N) (hf : ∀ n, F.N n ≤ (G.N n).comap f) :
    F.submodule →ₗ[reesAlgebra I] G.submodule :=
  ((PolynomialModule.mapLinear f).restrictScalars (reesAlgebra I)).restrict fun x hx ↦
    (G.mem_submodule _).mpr fun n ↦ by simpa using hf n ((F.mem_submodule _).mp hx n)

/-- The induced map of Rees modules applies `f` to every coefficient. -/
@[simp]
theorem coe_submoduleMap (f : M →ₗ[R] N) (hf : ∀ n, F.N n ≤ (G.N n).comap f) (x : F.submodule) :
    (F.submoduleMap G f hf x : PolynomialModule R N) = PolynomialModule.map R f x := by
  rw [submoduleMap, LinearMap.coe_restrict_apply, LinearMap.restrictScalars_apply,
    PolynomialModule.mapLinear_apply]

/-- The degree-`n` coefficient of the image of `x` is the image of the degree-`n` coefficient
of `x`. -/
@[simp]
theorem submoduleCoeff_submoduleMap (f : M →ₗ[R] N) (hf : ∀ n, F.N n ≤ (G.N n).comap f)
    (n : ℕ) (x : F.submodule) :
    G.submoduleCoeff n (F.submoduleMap G f hf x) =
      ⟨f (F.submoduleCoeff n x), hf n (F.submoduleCoeff n x).property⟩ :=
  Subtype.ext (by simp)

/-- The induced map of Rees modules sends the monomial `m tⁿ` to `f m tⁿ`. -/
@[simp]
theorem submoduleMap_submoduleSingle (f : M →ₗ[R] N) (hf : ∀ n, F.N n ≤ (G.N n).comap f)
    (n : ℕ) (m : F.N n) :
    F.submoduleMap G f hf (F.submoduleSingle n m) =
      G.submoduleSingle n ⟨f m, hf n m.property⟩ :=
  Subtype.ext (by simp [map_single])

variable (F) in
/-- The identity induces the identity of the Rees module. -/
@[simp]
theorem submoduleMap_id : F.submoduleMap F LinearMap.id (fun _ _ ↦ id) = LinearMap.id :=
  LinearMap.ext fun x ↦ Subtype.ext <| by
    rw [coe_submoduleMap, ← PolynomialModule.mapLinear_apply, PolynomialModule.mapLinear_id,
      LinearMap.id_apply, LinearMap.id_apply]

/-- The map of Rees modules induced by a composite is the composite of the induced maps. -/
theorem submoduleMap_comp (g : N →ₗ[R] P) (f : M →ₗ[R] N) (hg : ∀ n, G.N n ≤ (H.N n).comap g)
    (hf : ∀ n, F.N n ≤ (G.N n).comap f) :
    F.submoduleMap H (g ∘ₗ f) (fun n _ hm ↦ hg n (hf n hm)) =
      G.submoduleMap H g hg ∘ₗ F.submoduleMap G f hf :=
  LinearMap.ext fun x ↦ Subtype.ext <| by
    simp only [LinearMap.comp_apply, coe_submoduleMap, ← PolynomialModule.mapLinear_apply,
      PolynomialModule.mapLinear_comp]

end Map

/-- **The symbol map** `R_F(M) → gr_F M` of an `I`-filtration. It sends a Rees polynomial
`∑ mₙ tⁿ`, with `mₙ ∈ F.N n`, to the family of classes `[mₙ] ∈ F.N n ⧸ F.N (n + 1)`
(`Ideal.Filtration.toAssociatedGraded_apply`). -/
noncomputable def toAssociatedGraded : F.submodule.restrictScalars R →ₗ[R] F.AssociatedGraded where
  toFun f :=
    { toFun n := Submodule.Quotient.mk ⟨(f : PolynomialModule R M).coeff n, coeff_mem f n⟩
      support' := Trunc.mk ⟨(f : PolynomialModule R M).coeff.support.val, fun n ↦ by
        refine (em _).imp_right fun h ↦ ?_
        rw [Finset.mem_val, Finsupp.notMem_support_iff] at h
        simp [h]⟩ }
  -- Degreewise, the `n`-th coefficient is additive and `R`-linear, and so is the quotient map.
  map_add' f g := DFinsupp.ext fun n ↦
    (congrArg Submodule.Quotient.mk (Subtype.ext (_root_.add_apply _ _ n))).trans
      (Submodule.Quotient.mk_add _)
  map_smul' r f := DFinsupp.ext fun n ↦
    (congrArg Submodule.Quotient.mk (Subtype.ext (_root_.smul_apply _ r n))).trans
      (Submodule.Quotient.mk_smul _ r _)

variable {F}

/-- The degree-`n` component of the symbol of `f` is the class of the `n`-th coefficient of `f`. -/
@[simp]
theorem toAssociatedGraded_apply (f : F.submodule.restrictScalars R) (n : ℕ) :
    F.toAssociatedGraded f n =
      Submodule.Quotient.mk ⟨(f : PolynomialModule R M).coeff n, coeff_mem f n⟩ :=
  (rfl)

/-- The symbol of the monomial `m tⁿ`, for `m ∈ F.N n`, is the class of `m` in degree `n`. -/
@[simp]
theorem toAssociatedGraded_single {n : ℕ} {m : M} (hm : m ∈ F.N n) :
    F.toAssociatedGraded ⟨single R n m, single_mem_submodule hm⟩ =
      AssociatedGraded.mk F n ⟨m, hm⟩ := by
  ext i
  rw [toAssociatedGraded_apply, AssociatedGraded.mk_apply]
  by_cases h : n = i
  · subst h
    rw [DirectSum.of_eq_same]
    congr 1
    ext1
    simp
  · rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm h), Submodule.Quotient.mk_eq_zero]
    simp [h]

/-- The symbol of `f` vanishes exactly when the `n`-th coefficient of `f` lies in `F.N (n + 1)`
for every `n`. -/
theorem toAssociatedGraded_eq_zero_iff (f : F.submodule.restrictScalars R) :
    F.toAssociatedGraded f = 0 ↔ ∀ n, (f : PolynomialModule R M).coeff n ∈ F.N (n + 1) := by
  simp only [DirectSum.ext_iff, toAssociatedGraded_apply, DirectSum.zero_apply,
    gradedPiece_mk_eq_zero_iff]

variable (F) in
/-- Every element of `gr_F M` is the symbol of an element of the Rees module. -/
theorem toAssociatedGraded_surjective : Function.Surjective F.toAssociatedGraded := by
  intro y
  induction y using AssociatedGraded.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | mk n m => exact ⟨_, toAssociatedGraded_single m.property⟩
  | add y z hy hz =>
    obtain ⟨f, rfl⟩ := hy
    obtain ⟨g, rfl⟩ := hz
    exact ⟨f + g, map_add _ f g⟩

/-- **Semilinearity of the symbol map.** The symbol of `r • f`, for `r` in the Rees algebra, is
the symbol of `r` in `gr_I R` times the symbol of `f`. -/
theorem toAssociatedGraded_smul (r : reesAlgebra I) (f : F.submodule.restrictScalars R) :
    F.toAssociatedGraded (r • f) = reesAlgebra.toAssociatedGraded I r • F.toAssociatedGraded f := by
  -- Both sides are biadditive, so it suffices to treat a Rees monomial `a tⁱ` acting on a
  -- monomial `m tʲ`, which is the product rule `Ideal.Filtration.AssociatedGraded.mk_smul_mk`.
  induction r using DirectSum.Decomposition.inductionOn (reesAlgebra.grade I) with
  | zero => rw [zero_smul, map_zero, map_zero, zero_smul]
  | add r s hr hs => rw [add_smul, map_add, hr, hs, map_add, add_smul]
  | @homogeneous i r =>
    obtain ⟨r, hr⟩ := r
    obtain ⟨a, ha, har⟩ := reesAlgebra.mem_grade_iff.mp hr
    obtain rfl : r = ⟨monomial i a, reesAlgebra.monomial_mem.mpr ha⟩ := Subtype.ext har.symm
    induction f using submodule_induction_on with
    | zero => rw [smul_zero, map_zero, smul_zero]
    | single j m hm =>
      have h : (⟨monomial i a, reesAlgebra.monomial_mem.mpr ha⟩ : reesAlgebra I) •
          (⟨single R j m, single_mem_submodule hm⟩ : F.submodule.restrictScalars R) =
          ⟨single R (i + j) (a • m), single_mem_submodule (smul_mem_add ha hm)⟩ :=
        Subtype.ext (monomial_smul_single i a j m)
      rw [h, toAssociatedGraded_single, toAssociatedGraded_single hm,
        reesAlgebra.toAssociatedGraded_monomial ha, AssociatedGraded.mk_smul_mk]
    | add f g hf hg => rw [smul_add, map_add, hf, hg, map_add, smul_add]

/-- The monomial `m tⁿ` of the Rees module, for `m ∈ I • F.N n`, lies in `I R_F(M)`, the action of
the degree-zero part `I` of the Rees algebra. -/
theorem single_mem_map_algebraMap_smul_top {n : ℕ} {m : M} (hm : m ∈ I • F.N n) :
    (⟨single R n m, single_mem_submodule (Submodule.smul_le_right hm)⟩ :
        F.submodule.restrictScalars R) ∈
      (I.map (algebraMap R (reesAlgebra I)) • ⊤ :
        Submodule (reesAlgebra I) (F.submodule.restrictScalars R)) := by
  -- Each `m` is a sum of `a • m'` with `a ∈ I`, and `(a • m') tⁿ` is `a` acting on `m' tⁿ`.
  induction hm using Submodule.smul_induction_on' with
  | smul a ha m hm =>
    have h : (⟨single R n (a • m), single_mem_submodule (Submodule.smul_mem _ a hm)⟩ :
        F.submodule.restrictScalars R) =
        algebraMap R (reesAlgebra I) a • ⟨single R n m, single_mem_submodule hm⟩ :=
      Subtype.ext ((single_smul n a m).trans (algebraMap_smul (reesAlgebra I) a _).symm)
    exact h ▸ Submodule.smul_mem_smul (Ideal.mem_map_of_mem _ ha) Submodule.mem_top
  | add m₁ hm₁ m₂ hm₂ ih₁ ih₂ =>
    have h : (⟨single R n (m₁ + m₂), single_mem_submodule
        (add_mem (Submodule.smul_le_right hm₁) (Submodule.smul_le_right hm₂))⟩ :
        F.submodule.restrictScalars R) =
        ⟨single R n m₁, single_mem_submodule (Submodule.smul_le_right hm₁)⟩ +
          ⟨single R n m₂, single_mem_submodule (Submodule.smul_le_right hm₂)⟩ :=
      Subtype.ext (single_add n m₁ m₂)
    exact h ▸ add_mem ih₁ ih₂

/-- For the `I`-adic filtration `Iⁿ N`, a Rees polynomial lies in `I R_I(N)` exactly when its
`n`-th coefficient lies in `Iⁿ⁺¹ N` for every `n`. -/
theorem mem_map_algebraMap_smul_top_stableFiltration_iff {N : Submodule R M}
    (f : (I.stableFiltration N).submodule.restrictScalars R) :
    f ∈ (I.map (algebraMap R (reesAlgebra I)) • ⊤ :
        Submodule (reesAlgebra I) ((I.stableFiltration N).submodule.restrictScalars R)) ↔
      ∀ n, (f : PolynomialModule R M).coeff n ∈ I ^ (n + 1) • N := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · -- `I R_I(N)` is killed by the symbol map, since `I R[It]` is killed by the ring symbol map.
    refine (toAssociatedGraded_eq_zero_iff f).mp ?_
    refine Submodule.smul_induction_on h (fun a ha g _ ↦ ?_) fun g g' hg hg' ↦ ?_
    · rw [← reesAlgebra.ker_toAssociatedGraded] at ha
      rw [toAssociatedGraded_smul, ← RingHom.coe_coe, RingHom.mem_ker.mp ha, zero_smul]
    · rw [map_add, hg, hg', add_zero]
  · -- Write `f` as the sum of its monomials, each lying in `I R_I(N)`.
    rw [← sum_single_coeff_restrictScalars f]
    refine Submodule.sum_mem _ fun n _ ↦ single_mem_map_algebraMap_smul_top ?_
    rw [stableFiltration_N, ← Submodule.mul_smul, ← pow_succ']
    exact h n

/-- For the `I`-adic filtration `Iⁿ N`, the kernel of the symbol map is `I R_I(N)`. -/
theorem ker_toAssociatedGraded_stableFiltration (N : Submodule R M) :
    LinearMap.ker (I.stableFiltration N).toAssociatedGraded =
      (I.map (algebraMap R (reesAlgebra I)) • ⊤ : Submodule (reesAlgebra I)
        ((I.stableFiltration N).submodule.restrictScalars R)).restrictScalars R := by
  ext f
  rw [LinearMap.mem_ker, toAssociatedGraded_eq_zero_iff, Submodule.restrictScalars_mem,
    mem_map_algebraMap_smul_top_stableFiltration_iff]
  simp only [stableFiltration_N]

end Ideal.Filtration

namespace Ideal

section Adic

variable (I) in
/-- An `R`-linear map sending `N₁` into `N₂` sends `Iⁿ N₁` into `Iⁿ N₂`, that is, it is
compatible with the `I`-adic filtrations. -/
theorem stableFiltration_N_le_comap {N : Type*} [AddCommGroup N] [Module R N]
    {N₁ : Submodule R M} {N₂ : Submodule R N} (f : M →ₗ[R] N)
    (h : N₁ ≤ N₂.comap f) (n : ℕ) :
    (I.stableFiltration N₁).N n ≤ ((I.stableFiltration N₂).N n).comap f :=
  (smul_mono_right _ h).trans (Submodule.smul_comap_le_comap_smul f N₂ (I ^ n))

/-- A polynomial lies in the Rees module of the `I`-adic filtration of `N` exactly when its
degree-`n` coefficient lies in `Iⁿ N` for every `n`. -/
theorem mem_submodule_stableFiltration_iff {N : Submodule R M} {x : PolynomialModule R M} :
    x ∈ (I.stableFiltration N).submodule ↔ ∀ n, x.coeff n ∈ I ^ n • N :=
  Iff.rfl

/-- For the unit ideal, the Rees module of the adic filtration of `N` consists of the
polynomials with all coefficients in `N`. -/
theorem mem_submodule_stableFiltration_top_iff {N : Submodule R M} {x : PolynomialModule R M} :
    x ∈ ((⊤ : Ideal R).stableFiltration N).submodule ↔ ∀ n, x.coeff n ∈ N := by
  simp only [mem_submodule_stableFiltration_iff, Ideal.top_pow, Submodule.top_smul]

variable (I) in
/-- The constant vectors in `N` generate its adic Rees module over the Rees algebra. -/
theorem submodule_stableFiltration_eq_span (N : Submodule R M) :
    (I.stableFiltration N).submodule =
      Submodule.span (reesAlgebra I) (single R 0 '' (N : Set M)) := by
  have h := ((I.stableFiltration N).submodule_eq_span_le_iff_stable_ge 0).mpr
    (fun n _ ↦ by rw [stableFiltration_N, stableFiltration_N, ← Submodule.mul_smul, pow_succ'])
  simpa [stableFiltration_N] using h

variable (R M) in
/-- For the unit ideal, the Rees module of `M` is the whole polynomial module `M[t]`. -/
@[simp]
theorem submodule_stableFiltration_top_top :
    ((⊤ : Ideal R).stableFiltration (⊤ : Submodule R M)).submodule = ⊤ :=
  eq_top_iff.mpr fun _ _ ↦ mem_submodule_stableFiltration_top_iff.mpr fun _ ↦ trivial

/-- For the zero ideal, a polynomial lies in the Rees module of the adic filtration of `N`
exactly when its constant coefficient lies in `N` and its coefficients of positive degree
vanish. -/
theorem mem_submodule_stableFiltration_bot_iff {N : Submodule R M} {x : PolynomialModule R M} :
    x ∈ ((⊥ : Ideal R).stableFiltration N).submodule ↔ x.coeff 0 ∈ N ∧ ∀ n ≠ 0, x.coeff n = 0 := by
  have h (n : ℕ) (hn : n ≠ 0) : (⊥ : Ideal R) ^ n • N = ⊥ := by
    rw [Ideal.bot_pow hn, Submodule.bot_smul]
  rw [mem_submodule_stableFiltration_iff]
  refine ⟨fun hx ↦ ⟨by simpa using hx 0, fun n hn ↦ by simpa [h n hn] using hx n⟩,
    fun ⟨h0, hpos⟩ n ↦ ?_⟩
  obtain rfl | hn := eq_or_ne n 0
  · simpa using h0
  · simp [h n hn, hpos n hn]

end Adic

variable (I) (N : Submodule R M)

/-- The **Rees module quotient** `R_I(N) ⧸ I R_I(N)` of a submodule `N`: the quotient of the Rees
module `⨁ₙ Iⁿ N tⁿ` of the `I`-adic filtration by the action of `I` in degree zero. Its elements
are classes of Rees polynomials, and a Rees polynomial has zero class exactly when its `n`-th
coefficient lies in `Iⁿ⁺¹ N` for every `n` (`Ideal.ReesModuleQuotient.quotientMk_eq_zero_iff`).
It is a module over the Rees quotient `R[It] ⧸ I R[It]`, isomorphic to the associated graded
module `⨁ₙ Iⁿ N ⧸ Iⁿ⁺¹ N` (`Ideal.ReesModuleQuotient.equivAssociatedGraded`). -/
-- The Rees module is taken with its scalars restricted to `R`, so that its additive group
-- structure comes from `R`; the action of `R[It]` is still available on this carrier.
abbrev ReesModuleQuotient : Type v :=
  (I.stableFiltration N).submodule.restrictScalars R ⧸
    (I.map (algebraMap R (reesAlgebra I)) • ⊤ :
      Submodule (reesAlgebra I) ((I.stableFiltration N).submodule.restrictScalars R))

namespace ReesModuleQuotient

/-- The class `[x tⁿ]` in the Rees module quotient of an element `x ∈ Iⁿ N`, placed in
degree `n`. -/
noncomputable def mk (n : ℕ) : ↥((I.stableFiltration N).N n) →ₗ[R] I.ReesModuleQuotient N :=
  (Submodule.mkQ _).restrictScalars R ∘ₗ
    ((Submodule.restrictScalarsEquiv R (reesAlgebra I) _ _).symm.restrictScalars R).toLinearMap ∘ₗ
      Filtration.submoduleSingle _ n

variable {I N}

/-- The class of `x ∈ Iⁿ N` in degree `n` is the class of the Rees monomial `x tⁿ`. -/
theorem mk_apply (n : ℕ) (x : ↥((I.stableFiltration N).N n)) :
    mk I N n x = Submodule.Quotient.mk
      ⟨single R n (x : M), Filtration.single_mem_submodule x.property⟩ :=
  (rfl)

/-- The class of a Rees polynomial in the Rees module quotient vanishes exactly when its `n`-th
coefficient lies in `Iⁿ⁺¹ N` for every `n`. -/
theorem quotientMk_eq_zero_iff (f : (I.stableFiltration N).submodule.restrictScalars R) :
    (Submodule.Quotient.mk f : I.ReesModuleQuotient N) = 0 ↔
      ∀ n, (f : PolynomialModule R M).coeff n ∈ I ^ (n + 1) • N := by
  rw [Submodule.Quotient.mk_eq_zero, Filtration.mem_map_algebraMap_smul_top_stableFiltration_iff]

/-- The class of `x ∈ Iⁿ N` in degree `n` of the Rees module quotient vanishes exactly when
`x ∈ Iⁿ⁺¹ N`. -/
theorem mk_eq_zero_iff {n : ℕ} (x : ↥((I.stableFiltration N).N n)) :
    mk I N n x = 0 ↔ (x : M) ∈ (I.stableFiltration N).N (n + 1) := by
  rw [mk_apply, quotientMk_eq_zero_iff, stableFiltration_N (i := n + 1)]
  exact ⟨fun h ↦ by simpa using h n, coeff_single_mem (P := fun i ↦ I ^ (i + 1) • N)⟩

/-- The kernel of the degree-`n` class map is `Iⁿ⁺¹ N`, inside `Iⁿ N`. -/
theorem ker_mk (n : ℕ) :
    LinearMap.ker (mk I N n) =
      Submodule.comap ((I.stableFiltration N).N n).subtype ((I.stableFiltration N).N (n + 1)) := by
  ext x
  rw [LinearMap.mem_ker, mk_eq_zero_iff, Submodule.mem_comap, Submodule.subtype_apply]

variable (I N) in
/-- The inclusion `Iⁿ N ⧸ Iⁿ⁺¹ N → R_I(N) ⧸ I R_I(N)` of the degree-`n` piece, sending the class
of `x ∈ Iⁿ N` to the class of the Rees monomial `x tⁿ` (`Ideal.ReesModuleQuotient.of_mk`). -/
noncomputable def of (n : ℕ) :
    (I.stableFiltration N).GradedPiece n →ₗ[R] I.ReesModuleQuotient N :=
  Submodule.liftQ _ (mk I N n) fun x hx ↦ (mk_eq_zero_iff x).mpr hx

/-- The degree-`n` inclusion sends the class of `x ∈ Iⁿ N` to the class of `x tⁿ`. -/
@[simp]
theorem of_mk (n : ℕ) (x : ↥((I.stableFiltration N).N n)) :
    of I N n (Submodule.Quotient.mk x) = mk I N n x :=
  Submodule.liftQ_apply _ _ _

/-- The degree inclusions assembled on the associated graded module send the symbol of a Rees
polynomial to its class. -/
private theorem toModule_of_toAssociatedGraded
    (f : (I.stableFiltration N).submodule.restrictScalars R) :
    DirectSum.toModule R ℕ _ (of I N) ((I.stableFiltration N).toAssociatedGraded f) =
      Submodule.Quotient.mk f := by
  induction f using Filtration.submodule_induction_on with
  | zero => rw [map_zero, map_zero, Submodule.Quotient.mk_zero]
  | single n m hm =>
    rw [Filtration.toAssociatedGraded_single hm, Filtration.AssociatedGraded.mk_apply,
      ← DirectSum.lof_eq_of R, DirectSum.toModule_lof, of_mk, mk_apply]
  | add f g hf hg => rw [map_add, map_add, hf, hg, Submodule.Quotient.mk_add]

private theorem bijective_toModule_of :
    Function.Bijective (DirectSum.toModule R ℕ _ (of I N)) := by
  refine ⟨(injective_iff_map_eq_zero _).mpr fun y hy ↦ ?_, fun q ↦ ?_⟩
  · obtain ⟨f, rfl⟩ := Filtration.toAssociatedGraded_surjective _ y
    rw [toModule_of_toAssociatedGraded, Submodule.Quotient.mk_eq_zero] at hy
    rwa [← LinearMap.mem_ker, Filtration.ker_toAssociatedGraded_stableFiltration,
      Submodule.restrictScalars_mem]
  · obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    exact ⟨_, toModule_of_toAssociatedGraded f⟩

variable (I N) in
/-- **The Rees module quotient is the associated graded module.** The symbol map induces an
`R`-linear isomorphism `R_I(N) ⧸ I R_I(N) ≃ ⨁ₙ Iⁿ N ⧸ Iⁿ⁺¹ N`, sending the class of a Rees
polynomial `∑ mₙ tⁿ` to the family of classes `[mₙ]`
(`Ideal.ReesModuleQuotient.equivAssociatedGraded_quotientMk`). It intertwines the actions of
`R[It] ⧸ I R[It]` and `gr_I R` (`Ideal.ReesModuleQuotient.equivAssociatedGraded_smul`). -/
noncomputable def equivAssociatedGraded :
    I.ReesModuleQuotient N ≃ₗ[R] (I.stableFiltration N).AssociatedGraded :=
  (LinearEquiv.ofBijective _ bijective_toModule_of).symm

/-- The inverse isomorphism is assembled from the degree inclusions. -/
theorem equivAssociatedGraded_symm_apply (y : (I.stableFiltration N).AssociatedGraded) :
    (equivAssociatedGraded I N).symm y = DirectSum.toModule R ℕ _ (of I N) y :=
  (rfl)

/-- The isomorphism sends the class of a Rees polynomial to its symbol. -/
@[simp]
theorem equivAssociatedGraded_quotientMk (f : (I.stableFiltration N).submodule.restrictScalars R) :
    equivAssociatedGraded I N (Submodule.Quotient.mk f) =
      (I.stableFiltration N).toAssociatedGraded f := by
  apply (equivAssociatedGraded I N).symm.injective
  rw [LinearEquiv.symm_apply_apply, equivAssociatedGraded_symm_apply,
    toModule_of_toAssociatedGraded]

/-- The isomorphism sends the class of `x ∈ Iⁿ N` in degree `n` of the Rees module quotient to
its class in degree `n` of the associated graded module. -/
@[simp]
theorem equivAssociatedGraded_mk (n : ℕ) (x : ↥((I.stableFiltration N).N n)) :
    equivAssociatedGraded I N (mk I N n x) = Filtration.AssociatedGraded.mk _ n x := by
  rw [mk_apply, equivAssociatedGraded_quotientMk, Filtration.toAssociatedGraded_single]

/-- The inverse isomorphism sends the class of `x ∈ Iⁿ N` in degree `n` of the associated graded
module to the class of the Rees monomial `x tⁿ`. -/
@[simp]
theorem equivAssociatedGraded_symm_mk (n : ℕ) (x : ↥((I.stableFiltration N).N n)) :
    (equivAssociatedGraded I N).symm (Filtration.AssociatedGraded.mk _ n x) = mk I N n x := by
  rw [LinearEquiv.symm_apply_eq, equivAssociatedGraded_mk]

/-- The degree-`n` inclusion corresponds to the summand inclusion of the associated graded
module. -/
@[simp]
theorem equivAssociatedGraded_of (n : ℕ) (x : (I.stableFiltration N).GradedPiece n) :
    equivAssociatedGraded I N (of I N n x) = DirectSum.of _ n x := by
  apply (equivAssociatedGraded I N).symm.injective
  rw [LinearEquiv.symm_apply_apply, equivAssociatedGraded_symm_apply, ← DirectSum.lof_eq_of R,
    DirectSum.toModule_lof]

/-- **Scalar compatibility.** The isomorphism with the associated graded module is semilinear
along the isomorphism `R[It] ⧸ I R[It] ≃ gr_I R` of `Ideal.ReesQuotient.equivAssociatedGraded`. -/
theorem equivAssociatedGraded_smul (q : I.ReesQuotient) (x : I.ReesModuleQuotient N) :
    equivAssociatedGraded I N (q • x) =
      ReesQuotient.equivAssociatedGraded I q • equivAssociatedGraded I N x := by
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [Module.Quotient.mk_smul_mk, equivAssociatedGraded_quotientMk,
    equivAssociatedGraded_quotientMk, ReesQuotient.equivAssociatedGraded_quotientMk,
    Filtration.toAssociatedGraded_smul]

/-- **Product rule.** The class of `a ∈ Iⁱ` in the Rees quotient times the class of `x ∈ Iʲ N` is
the class of `a • x` in degree `i + j`. -/
@[simp]
theorem mk_smul_mk {i j : ℕ} (a : ↥(I ^ i)) (x : ↥((I.stableFiltration N).N j)) :
    ReesQuotient.mk I i a • mk I N j x =
      mk I N (i + j) ⟨(a : R) • (x : M), Filtration.smul_mem_add a.property x.property⟩ := by
  apply (equivAssociatedGraded I N).injective
  rw [equivAssociatedGraded_smul, ReesQuotient.equivAssociatedGraded_mk, equivAssociatedGraded_mk,
    equivAssociatedGraded_mk, Filtration.AssociatedGraded.mk_smul_mk]

variable (I N) in
/-- The degree-`n` coefficient `R_I(N) ⧸ I R_I(N) → Iⁿ N ⧸ Iⁿ⁺¹ N`, sending the class of a Rees
polynomial to the class of its `n`-th coefficient
(`Ideal.ReesModuleQuotient.coeff_quotientMk`). -/
noncomputable def coeff (n : ℕ) :
    I.ReesModuleQuotient N →ₗ[R] (I.stableFiltration N).GradedPiece n :=
  DirectSum.component R ℕ _ n ∘ₗ (equivAssociatedGraded I N).toLinearMap

/-- The degree-`n` coefficient is the degree-`n` component under the isomorphism with the
associated graded module. -/
theorem coeff_apply (n : ℕ) (q : I.ReesModuleQuotient N) :
    coeff I N n q = equivAssociatedGraded I N q n :=
  (rfl)

/-- The degree-`n` coefficient of the class of a Rees polynomial `f` is the class of the `n`-th
coefficient of `f`. -/
@[simp]
theorem coeff_quotientMk (n : ℕ) (f : (I.stableFiltration N).submodule.restrictScalars R) :
    coeff I N n (Submodule.Quotient.mk f) =
      Submodule.Quotient.mk ⟨(f : PolynomialModule R M).coeff n, Filtration.coeff_mem f n⟩ := by
  rw [coeff_apply, equivAssociatedGraded_quotientMk, Filtration.toAssociatedGraded_apply]

/-- Two elements of the Rees module quotient with the same coefficients in every degree are
equal. -/
theorem ext_coeff {p q : I.ReesModuleQuotient N} (h : ∀ n, coeff I N n p = coeff I N n q) :
    p = q :=
  (equivAssociatedGraded I N).injective (DirectSum.ext h)

/-- Elements of the Rees module quotient are equal exactly when all their coefficients agree. -/
theorem ext_coeff_iff {p q : I.ReesModuleQuotient N} :
    p = q ↔ ∀ n, coeff I N n p = coeff I N n q :=
  ⟨fun h _ ↦ h ▸ rfl, ext_coeff⟩

/-- The degree-`n` coefficient retracts the degree-`n` inclusion. -/
@[simp]
theorem coeff_of_self (n : ℕ) (x : (I.stableFiltration N).GradedPiece n) :
    coeff I N n (of I N n x) = x := by
  rw [coeff_apply, equivAssociatedGraded_of, DirectSum.of_eq_same]

variable (I N) in
/-- The inclusion of the degree-`n` quotient piece into the Rees module quotient is injective. -/
theorem of_injective (n : ℕ) : Function.Injective (of I N n) :=
  Function.LeftInverse.injective (g := coeff I N n) (coeff_of_self n)

/-- A homogeneous class vanishes exactly when its input in the quotient piece vanishes. -/
@[simp]
theorem of_eq_zero_iff {n : ℕ} (x : (I.stableFiltration N).GradedPiece n) :
    of I N n x = 0 ↔ x = 0 :=
  map_eq_zero_iff _ (of_injective I N n)

/-- The degree-`n` coefficient kills the pieces of every other degree. -/
theorem coeff_of_of_ne {m n : ℕ} (h : m ≠ n) (x : (I.stableFiltration N).GradedPiece m) :
    coeff I N n (of I N m x) = 0 := by
  rw [coeff_apply, equivAssociatedGraded_of, DirectSum.of_eq_of_ne _ _ _ h.symm]

/-- The degree-`n` coefficient of the class of `x ∈ Iⁿ N` in degree `n` is the class of `x`. -/
@[simp]
theorem coeff_mk_self (n : ℕ) (x : ↥((I.stableFiltration N).N n)) :
    coeff I N n (mk I N n x) = Submodule.Quotient.mk x := by
  rw [← of_mk, coeff_of_self]

/-- The degree-`n` coefficient of a class placed in another degree vanishes. -/
theorem coeff_mk_of_ne {m n : ℕ} (h : m ≠ n) (x : ↥((I.stableFiltration N).N m)) :
    coeff I N n (mk I N m x) = 0 := by
  rw [← of_mk, coeff_of_of_ne h]

/-- Every element of the Rees module quotient is the finite sum of the inclusions of its
coefficients, over the degrees in which its image in the associated graded module is nonzero. -/
theorem sum_of_coeff [∀ n (x : (I.stableFiltration N).GradedPiece n), Decidable (x ≠ 0)]
    (q : I.ReesModuleQuotient N) :
    ∑ n ∈ (equivAssociatedGraded I N q).support, of I N n (coeff I N n q) = q := by
  apply (equivAssociatedGraded I N).injective
  simp_rw [map_sum, equivAssociatedGraded_of, coeff_apply]
  exact DirectSum.sum_support_of _

/-- The class of a Rees polynomial `f` is the sum of the inclusions of its coefficients, over the
support of `f`. -/
theorem sum_of_coeff_quotientMk (f : (I.stableFiltration N).submodule.restrictScalars R) :
    ∑ n ∈ (f : PolynomialModule R M).coeff.support,
        of I N n (coeff I N n (Submodule.Quotient.mk f)) = Submodule.Quotient.mk f := by
  simp only [coeff_quotientMk, of_mk, mk_apply]
  conv_rhs => rw [← Filtration.sum_single_coeff_restrictScalars f]
  exact (map_sum (Submodule.mkQ _) _ _).symm

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

variable (I N) in
/-- **The semilinear comparison.** The isomorphism `R_I(N) ⧸ I R_I(N) ≃ ⨁ₙ Iⁿ N ⧸ Iⁿ⁺¹ N` of
`Ideal.ReesModuleQuotient.equivAssociatedGraded`, as an equivalence semilinear along the
isomorphism `R[It] ⧸ I R[It] ≃ gr_I R` of `Ideal.ReesQuotient.equivAssociatedGraded`. -/
noncomputable def equivAssociatedGradedₛₗ :
    I.ReesModuleQuotient N ≃ₛₗ[((ReesQuotient.equivAssociatedGraded I).toRingEquiv :
      I.ReesQuotient →+* I.AssociatedGraded)] (I.stableFiltration N).AssociatedGraded where
  toFun := equivAssociatedGraded I N
  invFun := (equivAssociatedGraded I N).symm
  map_add' := map_add _
  map_smul' := equivAssociatedGraded_smul
  left_inv := (equivAssociatedGraded I N).left_inv
  right_inv := (equivAssociatedGraded I N).right_inv

/-- The semilinear comparison agrees with `Ideal.ReesModuleQuotient.equivAssociatedGraded`. -/
@[simp]
theorem equivAssociatedGradedₛₗ_apply (x : I.ReesModuleQuotient N) :
    equivAssociatedGradedₛₗ I N x = equivAssociatedGraded I N x :=
  (rfl)

/-- The inverse of the semilinear comparison agrees with the inverse of
`Ideal.ReesModuleQuotient.equivAssociatedGraded`. -/
@[simp]
theorem equivAssociatedGradedₛₗ_symm_apply (y : (I.stableFiltration N).AssociatedGraded) :
    (equivAssociatedGradedₛₗ I N).symm y = (equivAssociatedGraded I N).symm y :=
  (rfl)

/-- **Generation in degree zero.** The degree-zero classes of a generating set of `N` generate
the Rees module quotient over the Rees quotient. -/
theorem span_image_mk_zero_eq_top {s : Set ↥((I.stableFiltration N).N 0)}
    (hs : Submodule.span R s = ⊤) :
    Submodule.span I.ReesQuotient (mk I N 0 '' s) = ⊤ := by
  -- Transport generation in degree zero of `gr_I(N)` along the semilinear isomorphism.
  have h := congrArg (Submodule.map (equivAssociatedGradedₛₗ I N).symm.toLinearMap)
    (Filtration.AssociatedGraded.span_image_mk_zero_eq_top (F := I.stableFiltration N)
      (fun k ↦ by simp) hs)
  rw [Submodule.map_span, Submodule.map_top, LinearEquiv.range, Set.image_image] at h
  simpa only [LinearEquiv.coe_toLinearMap, equivAssociatedGradedₛₗ_symm_apply,
    equivAssociatedGraded_symm_mk] using h

variable (I N) in
/-- The degree-zero classes, that is, the classes of the constants `x ∈ N`, generate the Rees
module quotient over the Rees quotient. -/
theorem span_range_mk_zero_eq_top :
    Submodule.span I.ReesQuotient (Set.range (mk I N 0)) = ⊤ := by
  simpa only [Set.image_univ] using span_image_mk_zero_eq_top Submodule.span_univ

/-- If `N` is finitely generated, the Rees module quotient is a finite module over the Rees
quotient. -/
theorem finite_of_fg (hN : N.FG) : Module.Finite I.ReesQuotient (I.ReesModuleQuotient N) := by
  classical
  -- Transport the finiteness of `gr_I(N)` over `gr_I R` along the semilinear isomorphism.
  obtain ⟨s, hs⟩ := (Filtration.AssociatedGraded.finite_stableFiltration (I := I) hN).fg_top
  refine ⟨⟨s.image (equivAssociatedGradedₛₗ I N).symm, ?_⟩⟩
  rw [Finset.coe_image, ← LinearEquiv.coe_toLinearMap, ← Submodule.map_span, hs, Submodule.map_top,
    LinearEquiv.range]

end ReesModuleQuotient

end Ideal
