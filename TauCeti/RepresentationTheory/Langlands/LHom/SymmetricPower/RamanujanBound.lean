/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Langlands.LHom.SymmetricPower.WeakLift
public import TauCeti.RepresentationTheory.Langlands.SatakeParameter.Bound.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.Enumeration
import TauCeti.RingTheory.Ideal.LiesOver
import TauCeti.RingTheory.RamificationInertia.Bijective

/-!
# Symmetric power lifts and the Ramanujan bound

Langlands observed that the functoriality of symmetric powers implies the Ramanujan bound at the
unramified places. Let `π` be a representation of `GL_n` over the finite adeles with the Satake
parameter `t` at `v`, and let `q` be the order of the residue field at `v`. If `α` is an eigenvalue
of `t`, then `α ^ k` is an eigenvalue of `Sym^k t`. Suppose that, for arbitrarily large `k`, the
Satake parameter of some representation `P k` at `v` is `Sym^k t`, and that the eigenvalues of these
parameters lie between `q ^ (-θ)` and `q ^ θ`, for one `θ` that does not depend on `k`. Then
`q ^ (-θ) ≤ |α| ^ k ≤ q ^ θ` for arbitrarily large `k`, so `|α| = 1`.

For a unitary cuspidal representation of a general linear group over the adeles of a number field
the bound with `θ = 1 / 2` is a theorem of Jacquet and Shalika. So the Ramanujan bound at `v` for a
unitary cuspidal representation `π` of `GL₂` would follow from the existence of unitary cuspidal
symmetric power lifts `P k` at `v` for arbitrarily large `k`. Neither the theorem of Jacquet and
Shalika nor the existence of the lifts is proved here. The bound is a hypothesis on the given
representations `P k`, which need not be automorphic.

The lifts may exist only after a base change, to an extension that depends on `k`. This makes no
difference: at a place `w` above `v` of residue degree `f`, the parameter is `t ^ f` and the order
of the residue field is `q ^ f`, so `f` cancels in `|α| ^ (f k) ≤ q ^ (f θ)`.

*Weak* symmetric power lifts match the parameters at almost all places, provided that the given sets
of Frobenius elements are nonempty at almost all places, as we assume here. The exceptional places
may depend on `k`. If weak lifts of arbitrarily large degree satisfy one common bound `θ` at almost
all places, one gets less: for every `ε > 0` the eigenvalues lie between `q_v ^ (-ε)` and `q_v ^ ε`
for almost all `v`. If a single weak lift of degree `k ≠ 0` satisfies the bound `θ` at almost all
places, then `π` satisfies the bound `θ / k` at almost all places. For `k = 4` and `θ = 1 / 2` this
is `1 / 8`.

The condition that `θ` does not depend on `k` cannot be dropped. For a unitary Hecke character `μ`
the representation `μ ∘ det` of `GL₂` has the weak symmetric power lifts `μ ^ k ∘ det` of every
degree (`TauCeti.Langlands.LHom.isWeakLift_symmetricPowerFinTwo_detRepresentation`). Their best
exponent is `k / 2`, and that of `μ ∘ det` is `1 / 2`, not `0`
(`TauCeti.Langlands.isSatakeBoundedAt_detRepresentation_iff`).

## Main results

* `Representation.HasSatakeParameterAt.isSatakeBoundedAt_mul_iff_of_symmetricPower`: if `k ≠ 0`
  and the parameter of `P` at `v` is the `k`-th symmetric power of that of `π`, then `P` satisfies
  the bound `k θ` exactly if `π` satisfies the bound `θ`. The version
  `Representation.HasSatakeParameterAt.isSatakeBoundedAt_mul_iff_of_symmetricPower_pow_inertiaDeg`
  allows a base change.
* `Representation.HasSatakeParameterAt.isSatakeBoundedAt_zero_of_frequently_symmetricPower`:
  **Langlands' argument** at a place, for lifts of arbitrarily large degree with one common bound.
* `TauCeti.Langlands.LHom.IsWeakLift.eventually_isSatakeBoundedAt_div_of_symmetricPower`: if there
  are Frobenius elements at almost all places and a weak lift of degree `k ≠ 0` satisfies the bound
  `θ` at almost all places, then `π` satisfies the bound `θ / k` at almost all places.
* `TauCeti.Langlands.LHom.eventually_isSatakeBoundedAt_of_frequently_isWeakLift_symmetricPower`:
  if there are Frobenius elements at almost all places, weak lifts of arbitrarily large degree that
  satisfy one common bound `θ` at almost all places give every positive exponent at almost all
  places.

## References

* R. P. Langlands, *Problems in the theory of automorphic forms*, §8.
* H. Jacquet, J. A. Shalika, *On Euler products and the classification of automorphic
  representations I*, Amer. J. Math. 103 (1981).
* P. Allen et al., *Potential automorphy over CM fields*, Ann. of Math. 197 (2023), §1.
-/

public section

open Filter IsDedekindDomain Matrix

/-! ### One place -/

namespace Representation

variable {O F : Type*} [CommRing O] [IsDedekindDomain O] [Ring.HasFiniteQuotients O] [Field F]
  [Algebra O F] [IsFractionRing O F] {V : Type*} [AddCommGroup V] [Module ℂ V] {n m k : ℕ}
  {π : Representation ℂ (GL (Fin n) (FiniteAdeleRing O F)) V} {v : HeightOneSpectrum O}
  {t : GL (Fin n) ℂ} {s : GL (Fin m) ℂ} {θ : ℝ}

section BaseChange

variable {O' F' : Type*} [CommRing O'] [IsDedekindDomain O'] [Ring.HasFiniteQuotients O']
  [Field F'] [Algebra O' F'] [IsFractionRing O' F'] [Algebra O O'] [Algebra.IsIntegral O O']
  {U : Type*} [AddCommGroup U] [Module ℂ U]
  {P : Representation ℂ (GL (Fin m) (FiniteAdeleRing O' F')) U} {w : HeightOneSpectrum O'}

/-- **Bounds and symmetric powers, after a base change.** Let `w` be a place with residue degree `f`
over the place `v` below it, and let `k ≠ 0`. Let `π` have the Satake parameter `t` at `v`, and let
`P` have a Satake parameter at `w` with the characteristic polynomial of `Sym^k (t ^ f)`. Then `P`
satisfies the bound `k θ` at `w` exactly if `π` satisfies the bound `θ` at `v`. -/
theorem HasSatakeParameterAt.isSatakeBoundedAt_mul_iff_of_symmetricPower_pow_inertiaDeg
    (hk : k ≠ 0) (ht : π.HasSatakeParameterAt (w.under O) t) (hs : P.HasSatakeParameterAt w s)
    (h : s.val.charpoly = ((t ^ w.asIdeal.inertiaDeg O).val.symmetricPower k).charpoly) :
    P.IsSatakeBoundedAt w (k * θ) ↔ π.IsSatakeBoundedAt (w.under O) θ := by
  rw [hs.isSatakeBoundedAt_iff_abs_logb_le, ht.isSatakeBoundedAt_under_iff,
    ← forall_mem_spectrum_symmetricPower_abs_logb_norm_le_iff
      (A := (t ^ w.asIdeal.inertiaDeg O).val) (IsAlgClosed.splits _) hk]
  simp only [mem_spectrum_iff_isRoot_charpoly, h]

end BaseChange

section SameField

variable {U : Type*} [AddCommGroup U] [Module ℂ U]
  {P : Representation ℂ (GL (Fin m) (FiniteAdeleRing O F)) U}

/-- **Bounds and symmetric powers.** Let `k ≠ 0`, let `π` have the Satake parameter `t` at `v`, and
let `P` have a Satake parameter at `v` with the characteristic polynomial of `Sym^k t`. Then `P`
satisfies the bound `k θ` at `v` exactly if `π` satisfies the bound `θ`. -/
theorem HasSatakeParameterAt.isSatakeBoundedAt_mul_iff_of_symmetricPower
    (hk : k ≠ 0) (ht : π.HasSatakeParameterAt v t) (hs : P.HasSatakeParameterAt v s)
    (h : s.val.charpoly = (t.val.symmetricPower k).charpoly) :
    P.IsSatakeBoundedAt v (k * θ) ↔ π.IsSatakeBoundedAt v θ := by
  -- This is the case of the trivial extension, where `v` lies over itself with residue degree `1`.
  have hv : v.under O = v := HeightOneSpectrum.ext (Ideal.under_self _)
  have hf : v.asIdeal.inertiaDeg O = 1 :=
    Ideal.inertiaDeg_eq_one_of_surjective (S := O) Function.surjective_id _
  have ht' : π.HasSatakeParameterAt (v.under O) t := by rwa [hv]
  have key := ht'.isSatakeBoundedAt_mul_iff_of_symmetricPower_pow_inertiaDeg (θ := θ) hk hs
    (by rw [hf, pow_one, h])
  rwa [hv] at key

end SameField

/-- **Langlands' argument: symmetric powers and the Ramanujan bound.** Let `π` have the Satake
parameter `t` at `v`. Suppose that for arbitrarily large `k` there are a place `w` above `v` of an
extension that may depend on `k`, with residue degree `f`, and a representation `P k` over this
extension that has a Satake parameter at `w` with the characteristic polynomial of `Sym^k (t ^ f)`.
If all these `P k` satisfy a bound `θ` at `w` that does not depend on `k`, then all eigenvalues of
`t` have absolute value `1`.

The bound on `P k` is a hypothesis. For unitary cuspidal representations Jacquet and Shalika proved
it with `θ = 1 / 2`. -/
theorem HasSatakeParameterAt.isSatakeBoundedAt_zero_of_frequently_symmetricPower
    {O' F' U : ℕ → Type*} [∀ k, CommRing (O' k)] [∀ k, IsDedekindDomain (O' k)]
    [∀ k, Ring.HasFiniteQuotients (O' k)] [∀ k, Field (F' k)] [∀ k, Algebra (O' k) (F' k)]
    [∀ k, IsFractionRing (O' k) (F' k)] [∀ k, Algebra O (O' k)]
    [∀ k, Algebra.IsIntegral O (O' k)] [∀ k, AddCommGroup (U k)] [∀ k, Module ℂ (U k)]
    {m : ℕ → ℕ} {P : ∀ k, Representation ℂ (GL (Fin (m k)) (FiniteAdeleRing (O' k) (F' k))) (U k)}
    (ht : π.HasSatakeParameterAt v t)
    (h : ∃ᶠ k in atTop, ∃ w : HeightOneSpectrum (O' k), w.under O = v ∧
      (P k).IsSatakeBoundedAt w θ ∧ ∃ s, (P k).HasSatakeParameterAt w s ∧
        s.val.charpoly = ((t ^ w.asIdeal.inertiaDeg O).val.symmetricPower k).charpoly) :
    π.IsSatakeBoundedAt v 0 := by
  refine isSatakeBoundedAt_zero_of_frequently_div (θ := θ) ?_
  refine (h.and_eventually (eventually_ne_atTop 0)).mono ?_
  rintro k ⟨⟨w, rfl, hP, s, hs, hst⟩, hk⟩
  rw [← ht.isSatakeBoundedAt_mul_iff_of_symmetricPower_pow_inertiaDeg hk hs hst,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hk)]
  exact hP

end Representation

/-! ### Almost all places -/

namespace TauCeti.Langlands.LHom

variable {O F : Type*} [CommRing O] [IsDedekindDomain O] [Ring.HasFiniteQuotients O] [Field F]
  [Algebra O F] [IsFractionRing O F] {V : Type*} [AddCommGroup V] [Module ℂ V] {n m k : ℕ}
  {π : Representation ℂ (GL (Fin n) (FiniteAdeleRing O F)) V} {θ : ℝ}

section OneLift

variable {O' F' : Type*} [CommRing O'] [IsDedekindDomain O'] [Ring.HasFiniteQuotients O']
  [Field F'] [Algebra O' F'] [IsFractionRing O' F'] {V' U : Type*} [AddCommGroup V'] [Module ℂ V']
  [AddCommGroup U] [Module ℂ U]
  {π' : Representation ℂ (GL (Fin n) (FiniteAdeleRing O' F')) V'}
  {P : Representation ℂ (GL (Fin m) (FiniteAdeleRing O' F')) U}
  {W : Type*} [Group W] [TopologicalSpace W] {Ψ : HeightOneSpectrum O' → Set W}
  {e : Sym (Fin n) k ≃ Fin m}

/-- **Bounds for a weak symmetric power lift.** Let `P` be a weak lift of `π'` along `Sym^k` with
`k ≠ 0`. If there are Frobenius elements at almost all places, then at almost all places `P`
satisfies the bound `k θ` exactly if `π'` satisfies the bound `θ`, for every `θ`. -/
theorem IsWeakLift.eventually_forall_isSatakeBoundedAt_mul_iff_of_symmetricPower (hk : k ≠ 0)
    (h : (symmetricPower ℂ W e).IsWeakLift Ψ π' P) (hΨ : ∀ᶠ w in cofinite, (Ψ w).Nonempty) :
    ∀ᶠ w in cofinite, ∀ θ, P.IsSatakeBoundedAt w (k * θ) ↔ π'.IsSatakeBoundedAt w θ := by
  filter_upwards [isWeakLift_iff.1 h, hΨ] with w ⟨t, ht, h⟩ ⟨x, hx⟩ θ
  refine ht.isSatakeBoundedAt_mul_iff_of_symmetricPower hk (h x hx) ?_
  rw [coe_generalLinearHom_symmetricPower_apply, charpoly_reindex]

/-- **One weak symmetric power lift divides the exponent by its degree.** Let `π'` be a weak base
change of `π` to an extension `O'` of `O`, for instance `π` itself, and let `P` be a weak lift of
`π'` along `Sym^k` with `k ≠ 0`, with Frobenius elements at almost all places. If `P` satisfies the
bound `θ` at almost all places, then `π` satisfies the bound `θ / k` at almost all places. -/
theorem IsWeakLift.eventually_isSatakeBoundedAt_div_of_symmetricPower [Algebra O O']
    [Algebra.IsIntegral O O'] [FaithfulSMul O O'] (hk : k ≠ 0)
    (h : (symmetricPower ℂ W e).IsWeakLift Ψ π' P) (hΨ : ∀ᶠ w in cofinite, (Ψ w).Nonempty)
    (hπ : π.IsWeakBaseChange π') (hP : ∀ᶠ w in cofinite, P.IsSatakeBoundedAt w θ) :
    ∀ᶠ v in cofinite, π.IsSatakeBoundedAt v (θ / k) := by
  rw [← hπ.eventually_isSatakeBoundedAt_iff]
  filter_upwards [h.eventually_forall_isSatakeBoundedAt_mul_iff_of_symmetricPower hk hΨ, hP]
    with w h hP
  rw [← h, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hk)]
  exact hP

end OneLift

/-- **Weak symmetric power lifts of arbitrarily large degree** give the Ramanujan bound up to every
positive exponent. Suppose that for arbitrarily large `k` there are a weak base change `π' k` of `π`
to an extension that may depend on `k`, for instance `π` itself, and a weak lift `P k` of `π' k`
along `Sym^k` that satisfies the bound `θ` at almost all places, with one `θ` for all `k`, and that
there are Frobenius elements at almost all places. Then, for every `ε > 0`, `π` satisfies the bound
`ε` at almost all places. The exceptional places may depend on `ε`, because those of the weak lifts
may depend on `k`. -/
theorem eventually_isSatakeBoundedAt_of_frequently_isWeakLift_symmetricPower
    {O' F' V' U W : ℕ → Type*} [∀ k, CommRing (O' k)] [∀ k, IsDedekindDomain (O' k)]
    [∀ k, Ring.HasFiniteQuotients (O' k)] [∀ k, Field (F' k)] [∀ k, Algebra (O' k) (F' k)]
    [∀ k, IsFractionRing (O' k) (F' k)] [∀ k, Algebra O (O' k)]
    [∀ k, Algebra.IsIntegral O (O' k)] [∀ k, FaithfulSMul O (O' k)]
    [∀ k, AddCommGroup (V' k)] [∀ k, Module ℂ (V' k)] [∀ k, AddCommGroup (U k)]
    [∀ k, Module ℂ (U k)] [∀ k, Group (W k)] [∀ k, TopologicalSpace (W k)] {m : ℕ → ℕ}
    {π' : ∀ k, Representation ℂ (GL (Fin n) (FiniteAdeleRing (O' k) (F' k))) (V' k)}
    {P : ∀ k, Representation ℂ (GL (Fin (m k)) (FiniteAdeleRing (O' k) (F' k))) (U k)}
    {Ψ : ∀ k, HeightOneSpectrum (O' k) → Set (W k)} {e : ∀ k, Sym (Fin n) k ≃ Fin (m k)}
    (h : ∃ᶠ k in atTop, π.IsWeakBaseChange (π' k) ∧ (∀ᶠ w in cofinite, (Ψ k w).Nonempty) ∧
      (symmetricPower ℂ (W k) (e k)).IsWeakLift (Ψ k) (π' k) (P k) ∧
        ∀ᶠ w in cofinite, (P k).IsSatakeBoundedAt w θ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ v in cofinite, π.IsSatakeBoundedAt v ε := by
  obtain ⟨k, ⟨hπ, hΨ, hP, hθ⟩, hk, hkε⟩ := (h.and_eventually ((eventually_ne_atTop 0).and
    ((tendsto_const_div_atTop_nhds_zero_nat θ).eventually_lt_const hε))).exists
  exact (hP.eventually_isSatakeBoundedAt_div_of_symmetricPower hk hΨ hπ hθ).mono
    fun _ h ↦ h.mono hkε.le

end TauCeti.Langlands.LHom
