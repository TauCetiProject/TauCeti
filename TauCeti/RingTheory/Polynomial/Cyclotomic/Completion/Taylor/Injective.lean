/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Polynomial.Cyclotomic.Adjacency
public import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Taylor.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import TauCeti.FieldTheory.Minpoly.PowDvd
import TauCeti.RingTheory.AdicCompletion.Finite
import TauCeti.RingTheory.AdicCompletion.Noetherian
import TauCeti.RingTheory.Ideal.GoingUp
import TauCeti.RingTheory.Polynomial.Cyclotomic.Basic
import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Cofinal
import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Naturality
import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Restrict.Injective
import TauCeti.RingTheory.Polynomial.Cyclotomic.Roots
import TauCeti.RingTheory.Polynomial.Monic.RootAdjacent

/-!
# Taylor rigidity of cyclotomic completions

Let `R` be a domain and let `ζ` be a root of the cyclotomic polynomial `Φ_n` in an `R`-algebra `B`
containing `R`. Habiro's rigidity theorem says that the Taylor expansion
`TauCeti.CycloCompletion.taylorAt : R[q]^S → B⟦X⟧` at `ζ` is injective when the set of orders
`S ∋ n` is connected over `R` (`TauCeti.IsCycloAdjConnected`) and `R` is `p`-adically separated
for every odd prime `p` dividing `n`, and for `p = 2` when `4 ∣ n`. Habiro states it for domains of
characteristic zero and roots in an algebraic closure of the fraction field. A connected cyclotomic
completion containing such a positive order is therefore a domain.

The proof restricts to the order `n`
(`TauCeti.CycloCompletion.restrict_injective_of_isCycloAdjConnected`) and changes coefficients to
the domain `D = R[ζ] / Q`, for a prime `Q` lying over `0`, which exists because `R[ζ]` is finite
over `R`. In `D` the image of `ζ` is a primitive `m`-th root of unity, where `m = n` if `n` is
nonzero in `R`, and `n = p ^ k * m` with `p ∤ m` if `R` has characteristic `p ∣ n`; then `Φ_n` is
a power of `Φ_m`. The domain `D` inherits the separation hypotheses because it is a finite
torsion-free `R`-module (`IsHausdorff.of_finite_of_isTorsionFree`). Over `D` the polynomial `Φ_n`
is a power of the product of the linear factors `q - ξ` at the primitive `m`-th roots of unity
`ξ`, so its completion is the completion along these factors. Adjacent roots `ξ`, `ξ'` give
Habiro's relation `q - ξ ⇒ q - ξ'` (`TauCeti.RootAdjacent.radicalRel`), and the primitive roots
are joined by chains of adjacent roots (`TauCeti.isChainConnectedOn_setOf_isPrimitiveRoot`). By the
chain theorem `TauCeti.PolyFamilyLimit.eq_zero_of_monicSeparates`, an element vanishing modulo
every power of `q - ζ` is zero, and vanishing modulo `(q - ζ) ^ k` is the vanishing of the first
`k` Taylor coefficients at `ζ`.

Both conditions matter. Over `ℤ` the orders `1` and `6` are not connected, as `Φ₆ - q Φ₁ = 1`, and
the expansion of `ℤ[q]^{1, 6}` at `1` forgets the component at the order `6`. Over `ℤ[i, 1/2]`,
which is not separated at `2`, the linear factors `q - i` and `q + i` of `Φ₄` are comaximal, and
the expansion at `i` forgets the component at `-i`.

The separation is not needed when `Φ_n` is irreducible over a field `F` containing `R`
(`TauCeti.CycloCompletion.taylorAt_injective_of_irreducible`). Every index of `R[q]^{n}` is a power
`Φ_n ^ k`, and an element whose first `k` Taylor coefficients at `ζ` vanish has a representative
modulo `Φ_n ^ k` divisible by `(q - ζ) ^ k`. The irreducible `Φ_n` is separable over `F`
(`Polynomial.separable_cyclotomic_of_irreducible`), so `Φ_n ^ k` divides that representative
(`Polynomial.Monic.pow_dvd_iff_X_sub_C_pow_dvd_map`). This is Galois descent: as `Φ_n` is
irreducible over the fraction field of `R`, vanishing to order `k` at one root of `Φ_n` is vanishing
to order `k` at all its roots, and so divisibility by `Φ_n ^ k`. For instance `ℤ[1/3][q]^{3}` is a
domain whose Taylor map at a root of `Φ₃` is injective, although `ℤ[1/3]` is not `3`-adically
separated.

## Main results

* `TauCeti.CycloCompletion.taylorAt_injective`: **Habiro's rigidity theorem.**
* `TauCeti.CycloCompletion.taylorAt_pos_injective`: its case for the full completion, at the set
  of all positive orders, over a domain that is `p`-adically separated for every prime `p`.
* `TauCeti.CycloCompletion.isDomain_of_isCycloAdjConnected`,
  `TauCeti.CycloCompletion.isDomain_int_of_isCycloAdjConnected`: a connected cyclotomic completion
  containing a positive order at which `R` is separated as above is a domain; over `ℤ`, any
  connected one containing a positive order.
* `TauCeti.CycloCompletion.isDomain_int_pos`: the Habiro ring `ℤ[q]^{ℕ_{>0}}` is a domain, as an
  instance.
* `TauCeti.CycloCompletion.taylorAt_injective_of_irreducible`,
  `TauCeti.CycloCompletion.isDomain_of_isCycloAdjConnected_of_irreducible`: rigidity, and the
  domain property, without separation when `Φ_n` is irreducible over a field containing `R`.

## References

* K. Habiro, *Cyclotomic completions of polynomial rings*, Publ. Res. Inst. Math. Sci. **40**
  (2004), 1127–1146, Theorem 5.1, Theorem 5.2 and Corollary 5.1, pp. 1137–1138.
-/

public section

open Polynomial Relation

namespace TauCeti

variable {R : Type*} [CommRing R]

namespace CycloCompletion

open PolyFamilyLimit

/-! ### Taylor rigidity -/

/-- Taylor rigidity in a domain, for the single order `n`, at a root `ζ` of `Φ_n`. -/
private theorem taylorAt_singleton_injective {A : Type*} [CommRing A] [IsDomain A] {n : ℕ}
    (hsep : ∀ p : ℕ, p.Prime → p ∣ n → (p ≠ 2 ∨ 4 ∣ n) → IsHausdorff (Ideal.span {(p : A)}) A)
    {ζ : A} (hζ' : aeval ζ (cyclotomic n A) = 0) :
    Function.Injective (taylorAt (Set.mem_singleton n) ζ hζ') := by
  have hroot : (cyclotomic n A).IsRoot ζ := by rwa [IsRoot.def, ← coe_aeval_eq_eval]
  obtain ⟨m, hm, hmn, hζ, e, he, hnm⟩ := exists_isPrimitiveRoot_of_isRoot_cyclotomic hroot
  have : NeZero m := .of_pos hm
  -- The submonoid generated by the linear factors at the primitive `m`-th roots of unity.
  set M := Submonoid.closure ((fun ξ ↦ X - C ξ) '' {ξ : A | IsPrimitiveRoot ξ m})
  have hdvd {ξ : A} (hξ : IsPrimitiveRoot ξ m) : X - C ξ ∣ cyclotomic n A :=
    (dvd_iff_isRoot.2 (hξ.isRoot_cyclotomic hm)).trans
      ((dvd_pow_self _ he).trans (dvd_of_eq hnm.symm))
  -- Its members divide powers of `Φ_n`, and `Φ_n` is a power of the product of the linear factors.
  have hM (F : A[X]) (hF : F ∈ M) : ∃ k, F ∣ cyclotomic n A ^ k := by
    induction hF using Submonoid.closure_induction with
    | mem F hF =>
      obtain ⟨ξ, hξ, rfl⟩ := hF
      exact ⟨1, (pow_one (cyclotomic n A)).symm ▸ hdvd hξ⟩
    | one => exact ⟨0, one_dvd _⟩
    | mul F G _ _ hF hG =>
      exact hF.elim fun a ha ↦ hG.elim fun b hb ↦
        ⟨a + b, pow_add (cyclotomic n A) a b ▸ mul_dvd_mul ha hb⟩
  have hΦ : cyclotomic n A ∈ M := by
    rw [hnm, cyclotomic_eq_prod_X_sub_primitiveRoots hζ]
    refine pow_mem (Submonoid.prod_mem M fun ξ hξ ↦ Submonoid.subset_closure ?_) e
    exact ⟨ξ, (mem_primitiveRoots hm).1 hξ, rfl⟩
  -- So the completion at `Φ_n` is the limit along `M`.
  have hd : Directed (· ∣ ·) fun F : M ↦ (F : A[X]) := directed_dvd_coe M
  have hMΦ (F : M) : ∃ f ∈ cycloIndex A {n}, (F : A[X]) ∣ f :=
    let ⟨k, hk⟩ := hM F F.property
    ⟨_, cyclotomic_pow_mem_cycloIndex (Set.mem_singleton n) k, hk⟩
  have hΦM (f : A[X]) (hf : f ∈ cycloIndex A {n}) : ∃ F : M, f ∣ F :=
    ⟨⟨f, cycloIndex_le_iff.2 (fun k hk ↦ (Set.mem_singleton_iff.1 hk) ▸ hΦ) hf⟩, dvd_rfl⟩
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦
    (EmbeddingLike.map_eq_zero_iff (f := cofinalEquiv hd hMΦ hΦM)).1 ?_
  -- By the chain theorem, it suffices that the image vanishes modulo every power of `X - ζ`.
  refine eq_zero_of_monicSeparates rfl (by rintro _ ⟨ξ, -, rfl⟩; exact monic_X_sub_C ξ)
    (t := {X - C ζ}) ?_ fun F hF ↦ ?_
  · have hc := isChainConnectedOn_setOf_isPrimitiveRoot hζ fun p hp hpm h2 ↦
      hsep p hp (hpm.trans hmn) (h2.imp_right (·.trans hmn))
    simpa only [Set.image_singleton] using monicSeparates_image_X_sub_C (Z' := {ζ})
      fun ξ hξ ↦ ⟨ζ, Set.mem_singleton ζ, hc.reflTransGen hζ hξ⟩
  -- Vanishing modulo `(X - ζ) ^ k` is the vanishing of the first `k` Taylor coefficients.
  obtain ⟨k, hk⟩ := Submonoid.mem_closure_singleton.1 hF
  let f : cycloIndex A {n} := ⟨_, cyclotomic_pow_mem_cycloIndex (Set.mem_singleton n) k⟩
  obtain ⟨p, hp⟩ := AdjoinRoot.mk_surjective (proj f x)
  -- The coordinate at `F` of the image of `x` is the class of the representative `p`.
  have hcoord : proj F (cofinalEquiv hd hMΦ hΦM x) = AdjoinRoot.mk (F : A[X]) p := by
    rw [proj_cofinalEquiv hd hMΦ hΦM (f := f) (hk ▸ pow_dvd_pow_of_dvd (hdvd hζ) k), ← hp,
      AdjoinRoot.algHomOfDvd_mk]
  rw [hcoord, AdjoinRoot.mk_eq_zero, ← hk, X_sub_C_pow_dvd_iff_forall_eval_hasseDeriv_eq_zero]
  intro i hi
  rw [← coe_aeval_eq_eval, ← coeff_taylorAt_of_proj_eq_mk (Set.mem_singleton n) ζ hζ'
    (f := f) (pow_dvd_pow _ hi) hp.symm, hx, map_zero]

/-- **Habiro's rigidity theorem.** Let `R` be a domain, let `S` be a set of orders connected over
`R`, and let `n ∈ S`. If `R` is `p`-adically separated for every odd prime `p` dividing `n`, and
for `p = 2` when `4 ∣ n`, then the Taylor expansion of `R[q]^S` at any root `ζ` of `Φ_n` in any
`R`-algebra `B` containing `R` is injective. -/
theorem taylorAt_injective [IsDomain R] {S : Set ℕ} (hS : IsCycloAdjConnected R S) {n : ℕ}
    (hn : n ∈ S)
    (hsep : ∀ p : ℕ, p.Prime → p ∣ n → (p ≠ 2 ∨ 4 ∣ n) → IsHausdorff (Ideal.span {(p : R)}) R)
    {B : Type*} [CommRing B] [Algebra R B] [FaithfulSMul R B] {ζ : B}
    (hζ : aeval ζ (cyclotomic n R) = 0) :
    Function.Injective (taylorAt hn ζ hζ) := by
  -- `A = R[ζ]` is finite over `R`. Lying over `0`, a prime `Q` of `A` gives the domain
  -- `D = A / Q`, a finite torsion-free `R`-module that inherits the separation hypotheses.
  let A := Algebra.adjoin R {ζ}
  let ζA : A := ⟨ζ, Algebra.self_mem_adjoin_singleton R ζ⟩
  have hζA : aeval ζA (cyclotomic n R) = 0 :=
    Subtype.val_injective (by rw [aeval_subalgebra_coe]; exact hζ)
  have hRA : Function.Injective (algebraMap R A) :=
    fun a b h ↦ FaithfulSMul.algebraMap_injective R B (congrArg Subtype.val h)
  have : Module.Finite R A :=
    Algebra.finite_adjoin_simple_of_isIntegral ⟨_, cyclotomic.monic n R, by rwa [← aeval_def]⟩
  obtain ⟨Q, hQ, hRD⟩ := Ideal.exists_isPrime_algebraMap_quotient_injective hRA
  let g : A →ₐ[R] A ⧸ Q := Ideal.Quotient.mkₐ R Q
  have : Module.Finite R (A ⧸ Q) :=
    Module.Finite.of_surjective g.toLinearMap (Ideal.Quotient.mkₐ_surjective R Q)
  have : Module.IsTorsionFree R (A ⧸ Q) := Module.isTorsionFree_iff_algebraMap_injective.2 hRD
  have hsepD (p : ℕ) (hp : p.Prime) (hpn : p ∣ n) (h2 : p ≠ 2 ∨ 4 ∣ n) :
      IsHausdorff (Ideal.span {(p : A ⧸ Q)}) (A ⧸ Q) := by
    have := (hsep p hp hpn h2).of_finite_of_isTorsionFree (M := A ⧸ Q)
    rwa [← IsHausdorff.map_algebraMap_iff (S := A ⧸ Q), Ideal.map_span, Set.image_singleton,
      map_natCast] at this
  -- The image of `ζ` in `D` is a root of `Φ_n`.
  have hζD : aeval (g ζA) (cyclotomic n (A ⧸ Q)) = 0 := by
    rw [← map_cyclotomic n (algebraMap R (A ⧸ Q)), aeval_map_algebraMap, aeval_algHom_apply, hζA,
      map_zero]
  -- Restriction to `{n}` and the coefficient change to `D` turn the expansion at `ζ ∈ A` into the
  -- expansion at its image in `D`, and the inclusion `A → B` turns it into the expansion at `ζ`.
  have hD (z : CycloCompletion R S) :
      taylorAt (Set.mem_singleton n) (g ζA) hζD
          (map (algebraMap R (A ⧸ Q)) {n} (restrict R (Set.singleton_subset_iff.2 hn) z)) =
        PowerSeries.map (g : A →+* A ⧸ Q) (taylorAt hn ζA hζA z) := by
    rw [taylorAt_map_algebraMap, taylorAt_restrict, taylorAt_algHom_apply hn hζA]
  have hB (z : CycloCompletion R S) :
      PowerSeries.map (A.val : A →+* B) (taylorAt hn ζA hζA z) = taylorAt hn ζ hζ z :=
    (taylorAt_algHom_apply hn hζA A.val z).symm
  intro x y hxy
  refine restrict_injective_of_isCycloAdjConnected hS (Set.singleton_nonempty n)
    (Set.singleton_subset_iff.2 hn)
    (map_injective hRD {n} (taylorAt_singleton_injective hsepD hζD ?_))
  rw [hD, hD]
  refine congrArg (PowerSeries.map (g : A →+* A ⧸ Q)) (PowerSeries.map_injective
    (A.val : A →+* B) Subtype.val_injective ?_)
  rwa [hB, hB]

/-- **Habiro's rigidity theorem for the full completion.** Let `R` be a domain over which the
positive orders are connected, that is, `p`-adically separated for every prime `p`. Then the Taylor
expansion of `R[q]^S`, `S` the set of all positive orders, at any root `ζ` of `Φ_n`, `n > 0`, in any
`R`-algebra `B` containing `R` is injective. -/
theorem taylorAt_pos_injective [IsDomain R] (hS : IsCycloAdjConnected R {m | 0 < m}) {n : ℕ}
    (hn : 0 < n) {B : Type*} [CommRing B] [Algebra R B] [FaithfulSMul R B] {ζ : B}
    (hζ : aeval ζ (cyclotomic n R) = 0) :
    Function.Injective (taylorAt (S := {m | 0 < m}) hn ζ hζ) :=
  taylorAt_injective hS hn (fun p hp _ _ ↦ isCycloAdjConnected_pos_iff.1 hS p hp) hζ

/-- **A connected cyclotomic completion is a domain** (Habiro, Corollary 5.1). Over a domain `R`,
if the set of orders `S` is connected and contains a positive order `n` at which `R` is separated
as in `TauCeti.CycloCompletion.taylorAt_injective`, then `R[q]^S` embeds in a power series ring
over a field. -/
theorem isDomain_of_isCycloAdjConnected [IsDomain R] {S : Set ℕ} (hS : IsCycloAdjConnected R S)
    {n : ℕ} (hn : n ∈ S) (hpos : 0 < n)
    (hsep : ∀ p : ℕ, p.Prime → p ∣ n → (p ≠ 2 ∨ 4 ∣ n) → IsHausdorff (Ideal.span {(p : R)}) R) :
    IsDomain (CycloCompletion R S) := by
  let K := AlgebraicClosure (FractionRing R)
  have hRK : Function.Injective (algebraMap R K) := by
    rw [IsScalarTower.algebraMap_eq R (FractionRing R) K]
    exact (algebraMap (FractionRing R) K).injective.comp (IsFractionRing.injective R _)
  have : FaithfulSMul R K := (faithfulSMul_iff_algebraMap_injective R K).2 hRK
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_root (cyclotomic n K) (degree_cyclotomic_pos n K hpos).ne'
  have hζ' : aeval ζ (cyclotomic n R) = 0 := by
    rwa [← eval_map_algebraMap, map_cyclotomic]
  exact (taylorAt_injective hS hn hsep hζ').isDomain _

/-- Over `ℤ`, a connected cyclotomic completion with a positive order is a domain. -/
theorem isDomain_int_of_isCycloAdjConnected {S : Set ℕ} (hS : IsCycloAdjConnected ℤ S) {n : ℕ}
    (hn : n ∈ S) (hpos : 0 < n) : IsDomain (CycloCompletion ℤ S) :=
  isDomain_of_isCycloAdjConnected hS hn hpos fun _ hp _ _ ↦ hp.isHausdorff_int_span_singleton

/-- The Habiro ring `ℤ[q]^{ℕ_{>0}}`, the integral completion at all positive orders, is a domain
(Habiro, Corollary 5.1). -/
instance isDomain_int_pos : IsDomain (CycloCompletion ℤ {n | 0 < n}) :=
  isDomain_int_of_isCycloAdjConnected isCycloAdjConnected_int_pos (n := 1) Nat.one_pos Nat.one_pos

/-! ### Rigidity when `Φ_n` is irreducible -/

/-- **Taylor rigidity at an irreducible `Φ_n`.** Let `S` be a set of orders connected over `R`, and
let `n ∈ S` be an order such that `Φ_n` is irreducible over a field `F` containing `R`. Then the
Taylor expansion of `R[q]^S` at any root `ζ` of `Φ_n` in any `R`-algebra `B` containing `R` is
injective. Unlike `TauCeti.CycloCompletion.taylorAt_injective`, no separation of `R` is needed. -/
theorem taylorAt_injective_of_irreducible {S : Set ℕ} (hS : IsCycloAdjConnected R S) {n : ℕ}
    (hn : n ∈ S) {F : Type*} [Field F] [Algebra R F] [FaithfulSMul R F]
    (hirr : Irreducible (cyclotomic n F)) {B : Type*} [CommRing B] [Algebra R B]
    [FaithfulSMul R B] {ζ : B} (hζ : aeval ζ (cyclotomic n R) = 0) :
    Function.Injective (taylorAt hn ζ hζ) := by
  have hirr' : Irreducible ((cyclotomic n R).map (algebraMap R F)) := by rwa [map_cyclotomic]
  have hsep : ((cyclotomic n R).map (algebraMap R F)).Separable := by
    rw [map_cyclotomic]
    exact separable_cyclotomic_of_irreducible hirr
  -- On `R[q]^{n}`: every index is a power `Φ_n ^ k`, and an element whose first `k` Taylor
  -- coefficients vanish has a representative modulo `Φ_n ^ k` divisible by `(X - ζ) ^ k`.
  have hsingle : Function.Injective (taylorAt (Set.mem_singleton n) ζ hζ) := by
    refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
    ext f
    obtain ⟨k, hk⟩ : ∃ k, cyclotomic n R ^ k = f :=
      Submonoid.mem_closure_singleton.1 (by simpa [cycloIndex_def] using f.property)
    obtain ⟨g, hg⟩ := AdjoinRoot.mk_surjective (proj f x)
    rw [map_zero, ← hg, AdjoinRoot.mk_eq_zero, ← hk,
      (cyclotomic.monic n R).pow_dvd_iff_X_sub_C_pow_dvd_map hirr' hsep hζ,
      X_sub_C_pow_dvd_iff_forall_eval_hasseDeriv_eq_zero]
    intro i hi
    rw [hasseDeriv_map, eval_map_algebraMap, ← coeff_taylorAt_of_proj_eq_mk (Set.mem_singleton n)
      ζ hζ (hk ▸ pow_dvd_pow _ hi) hg.symm, hx, map_zero]
  -- Restriction to `{n}` is injective and does not change the Taylor expansion.
  intro x y hxy
  refine restrict_injective_of_isCycloAdjConnected hS (Set.singleton_nonempty n)
    (Set.singleton_subset_iff.2 hn) (hsingle ?_)
  rwa [taylorAt_restrict, taylorAt_restrict]

/-- **A connected cyclotomic completion at an irreducible `Φ_n` is a domain.** If the set of orders
`S` is connected over `R` and contains an order `n` such that `Φ_n` is irreducible over a field `F`
containing `R`, then `R[q]^S` is a domain. By
`TauCeti.CycloCompletion.taylorAt_injective_of_irreducible` at the root of `Φ_n` in the field
`F[q]/(Φ_n)`, it embeds in the power series over that field. -/
theorem isDomain_of_isCycloAdjConnected_of_irreducible {S : Set ℕ}
    (hS : IsCycloAdjConnected R S) {n : ℕ} (hn : n ∈ S) {F : Type*} [Field F] [Algebra R F]
    [FaithfulSMul R F] (hirr : Irreducible (cyclotomic n F)) : IsDomain (CycloCompletion R S) := by
  have : Fact (Irreducible (cyclotomic n F)) := ⟨hirr⟩
  have : FaithfulSMul R (AdjoinRoot (cyclotomic n F)) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 <| by
      rw [IsScalarTower.algebraMap_eq R F]
      exact (algebraMap F _).injective.comp (FaithfulSMul.algebraMap_injective R F)
  have hζ : aeval (AdjoinRoot.root (cyclotomic n F)) (cyclotomic n R) = 0 := by
    rw [← aeval_map_algebraMap F, map_cyclotomic, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  exact (taylorAt_injective_of_irreducible hS hn hirr hζ).isDomain _

end CycloCompletion

end TauCeti
