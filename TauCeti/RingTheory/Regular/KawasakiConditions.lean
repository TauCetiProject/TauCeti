/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Torsion.Basic
public import TauCeti.RingTheory.KrullDimension.Secant
public import TauCeti.RingTheory.Regular.DSequence
public import TauCeti.RingTheory.Regular.Prefix.Product

/-!
# Kawasaki's conditions

Let `M` be a module over a local ring `(R, 𝔪)` and `rs = (r₁, …, rₛ)` a list, with prefix products
`I_j = (r₁)·(r₁, r₂)⋯(r₁, …, r_j)` (`TauCeti.prefixProduct`). Kawasaki's conditions on `rs`
quantify over every *auxiliary* list `r'₁, …, r'_{s'}` secant for `M ⧸ (rs) M`:

* (i) the reversed list `rₛ, …, r₁` is a d-sequence on `M ⧸ (r'₁, …, r'_{s'}) M`;
* (ii) writing `M' = M ⧸ (r'₁, …, r'_{s'}) M`, for all `m, n > 0` the `rₛᵐ`-torsion and the
  `(r₁, …, rₛ)`-torsion of `M' ⧸ I_{s-1}ⁿ M'` coincide;
* (iii) if `s' ≥ 1`, writing `M' = M ⧸ (r'₁, …, r'_{s'-1}) M`, if the last auxiliary element
  `r'_{s'}` is regular on `M' ⧸ (rs) M'`, then it is regular on `M'` and on `M' ⧸ I_sⁿ M'` for
  every `n > 0`.

Kawasaki's proposition asserts that every initial segment of a CM-secant sequence satisfies these
conditions, and Kawasaki's theorem on Cohen–Macaulay blowing-ups uses only the conditions: if a
secant list has Cohen–Macaulay terminal quotient and all its initial segments satisfy them, then
blowing up `M` along the last prefix product gives a Cohen–Macaulay module.

Clause (ii) is stated for every nonempty list, while Česnavičius states it only for `s ≥ 2`; the
two forms agree because for `s = 1` it holds automatically: `I₀ = R`, so `M' ⧸ I₀ⁿ M'` is zero.
In (iii) the auxiliary list is written `bs ++ [b]`, so `b = r'_{s'}`: the element whose regularity
is concluded is the last auxiliary element, not an element of `rs` (Česnavičius's printed
statement names `r_{s'}` instead, a misprint).

## Main definitions

* `TauCeti.KawasakiConditions M rs`: the list `rs` satisfies Kawasaki's conditions on `M`; the
  structure fields are the three clauses.

## Main results

* `TauCeti.KawasakiConditions.of_two_le_length`: builds the conditions from clause (ii) for
  `s ≥ 2` only, using `TauCeti.torsionBy_eq_torsionBySet_of_length_le_one` for `s ≤ 1`.
* `TauCeti.kawasakiConditions_nil`, `TauCeti.KawasakiConditions.of_subsingleton`: the empty list
  satisfies the conditions on every module, and every list satisfies them on the zero module.
* `LinearEquiv.kawasakiConditions_iff`: the conditions are invariant under linear equivalence.
* `TauCeti.KawasakiConditions.isDSequence_reverse`: the reversed list is a d-sequence on `M`.
* `TauCeti.KawasakiConditions.isSMulRegular`,
  `TauCeti.KawasakiConditions.isSMulRegular_quotient_prefixProduct_pow`: an element `b` that is
  secant and regular on the terminal quotient `M ⧸ (rs) M` is regular on `M` and on every
  `M ⧸ I_sⁿ M` with `n > 0`.
* `TauCeti.KawasakiConditions.prefixQuotient_of_isSecant`: **robustness**. If `rs` satisfies the
  conditions on `M` and `as` is secant for `M ⧸ (rs) M`, then `rs` satisfies them on
  `M ⧸ (as) M`.
* `TauCeti.kawasakiConditions_iff_of_supportDim_nonpos`: when the terminal quotient has
  support of dimension at most zero, only the empty auxiliary list occurs, and the conditions
  reduce to the reversed d-sequence property and the torsion identity on `M` itself.
* `TauCeti.kawasakiConditions_singleton_iff_of_supportDim_nonpos`: in that case `[r]` satisfies
  the conditions exactly when `r` is injective on `r M`.

## References

* K. Česnavičius, *Macaulayfication of Noetherian schemes*, Duke Math. J. 170 (2021),
  arXiv:1810.04493v2, Proposition 3.11 and Remark 3.12.
* T. Kawasaki, *On Macaulayfication of Noetherian schemes*, Trans. Amer. Math. Soc. 352 (2000).
-/

public section

open IsLocalRing Module Pointwise Submodule

namespace TauCeti

variable {R : Type*} [CommRing R] [IsLocalRing R] {M : Type*} [AddCommGroup M] [Module R M]
  {N : Type*} [AddCommGroup N] [Module R N]

variable (M) in
/-- A list `rs = (r₁, …, rₛ)` satisfies *Kawasaki's conditions* on `M` when, for every auxiliary
list secant for `M ⧸ (rs) M` (including the empty one), the following three clauses hold
(Česnavičius, Proposition 3.11 (i)–(iii)). Here `I_j = TauCeti.prefixProduct rs j`. -/
@[mk_iff]
structure KawasakiConditions (rs : List R) : Prop where
  /-- Clause (i): for every auxiliary list `as` secant for `M ⧸ (rs) M`, the reversed list
  `rₛ, …, r₁` is a d-sequence on `M ⧸ (as) M`. -/
  isDSequence_reverse_prefixQuotient : ∀ as : List R, IsSecant (prefixQuotient M rs) as →
    IsDSequence (prefixQuotient M as) rs.reverse
  /-- Clause (ii): for every auxiliary list `as` secant for `M ⧸ (rs) M`, with last entry `r` of
  `rs` and `M' = M ⧸ (as) M`, for all `m, n > 0` the `rᵐ`-torsion and the `(rs)`-torsion of
  `M' ⧸ I_{s-1}ⁿ M'` coincide. -/
  torsionBy_pow_eq_torsionBySet : ∀ as : List R, IsSecant (prefixQuotient M rs) as →
    ∀ r : R, rs.getLast? = some r → ∀ m n : ℕ, 0 < m → 0 < n →
      torsionBy R (prefixQuotient M as ⧸
          (prefixProduct rs (rs.length - 1) ^ n • ⊤ : Submodule R (prefixQuotient M as)))
          (r ^ m) =
        torsionBySet R (prefixQuotient M as ⧸
          (prefixProduct rs (rs.length - 1) ^ n • ⊤ : Submodule R (prefixQuotient M as)))
          (Ideal.ofList rs)
  /-- Clause (iii): for every auxiliary list `bs ++ [b]` secant for `M ⧸ (rs) M`, with
  `M' = M ⧸ (bs) M`, if `b` is regular on `M' ⧸ (rs) M'`, then it is regular on `M'` and on
  `M' ⧸ I_sⁿ M'` for every `n > 0`. -/
  isSMulRegular_of_isSMulRegular_prefixQuotient : ∀ (bs : List R) (b : R),
    IsSecant (prefixQuotient M rs) (bs ++ [b]) →
      IsSMulRegular (prefixQuotient (prefixQuotient M bs) rs) b →
        IsSMulRegular (prefixQuotient M bs) b ∧ ∀ n : ℕ, 0 < n →
          IsSMulRegular (prefixQuotient M bs ⧸
            (prefixProduct rs rs.length ^ n • ⊤ : Submodule R (prefixQuotient M bs))) b

omit [IsLocalRing R] in
/-- For a list of length at most one, clause (ii) of Kawasaki's conditions holds automatically:
`I₀ = R`, so `M ⧸ I₀ⁿ M` is zero and all its torsion submodules coincide. -/
theorem torsionBy_eq_torsionBySet_of_length_le_one {rs : List R} (hrs : rs.length ≤ 1) (n : ℕ)
    (a : R) (s : Set R) :
    torsionBy R (M ⧸ (prefixProduct rs (rs.length - 1) ^ n • ⊤ : Submodule R M)) a =
      torsionBySet R (M ⧸ (prefixProduct rs (rs.length - 1) ^ n • ⊤ : Submodule R M)) s := by
  have : Subsingleton (M ⧸ (prefixProduct rs (rs.length - 1) ^ n • ⊤ : Submodule R M)) := by
    simp [Nat.sub_eq_zero_of_le hrs, Ideal.top_pow]
  exact Subsingleton.elim _ _

/-- Builds `KawasakiConditions M rs` from clause (ii) for `s ≥ 2` only, as Česnavičius states
it: for `s ≤ 1` clause (ii) holds by `TauCeti.torsionBy_eq_torsionBySet_of_length_le_one`. -/
theorem KawasakiConditions.of_two_le_length {rs : List R}
    (h₁ : ∀ as : List R, IsSecant (prefixQuotient M rs) as →
      IsDSequence (prefixQuotient M as) rs.reverse)
    (h₂ : 2 ≤ rs.length → ∀ as : List R, IsSecant (prefixQuotient M rs) as →
      ∀ r : R, rs.getLast? = some r → ∀ m n : ℕ, 0 < m → 0 < n →
        torsionBy R (prefixQuotient M as ⧸
            (prefixProduct rs (rs.length - 1) ^ n • ⊤ : Submodule R (prefixQuotient M as)))
            (r ^ m) =
          torsionBySet R (prefixQuotient M as ⧸
            (prefixProduct rs (rs.length - 1) ^ n • ⊤ : Submodule R (prefixQuotient M as)))
            (Ideal.ofList rs))
    (h₃ : ∀ (bs : List R) (b : R), IsSecant (prefixQuotient M rs) (bs ++ [b]) →
      IsSMulRegular (prefixQuotient (prefixQuotient M bs) rs) b →
        IsSMulRegular (prefixQuotient M bs) b ∧ ∀ n : ℕ, 0 < n →
          IsSMulRegular (prefixQuotient M bs ⧸
            (prefixProduct rs rs.length ^ n • ⊤ : Submodule R (prefixQuotient M bs))) b) :
    KawasakiConditions M rs where
  isDSequence_reverse_prefixQuotient := h₁
  torsionBy_pow_eq_torsionBySet as has r hr m n hm hn :=
    if hlen : 2 ≤ rs.length then h₂ hlen as has r hr m n hm hn
    else torsionBy_eq_torsionBySet_of_length_le_one (by omega) n _ _
  isSMulRegular_of_isSMulRegular_prefixQuotient := h₃

omit [IsLocalRing R] in
/-- A linear equivalence `M ≃ N` induces `M ⧸ J M ≃ N ⧸ J N`. -/
private noncomputable def quotientSMulTopCongr (J : Ideal R) (e : M ≃ₗ[R] N) :
    (M ⧸ (J • ⊤ : Submodule R M)) ≃ₗ[R] N ⧸ (J • ⊤ : Submodule R N) :=
  Submodule.Quotient.equiv _ _ e (by rw [map_smul'', Submodule.map_top, LinearEquiv.range])

/-- The common transfer argument behind invariance under linear equivalence and robustness: if
each auxiliary list `bs` for `N` corresponds to the auxiliary list `pre ++ bs` for `M`, with
`M ⧸ (pre ++ bs) M ≃ N ⧸ (bs) N`, then Kawasaki's conditions pass from `M` to `N`. -/
private theorem KawasakiConditions.of_append_equiv {rs pre : List R}
    (h : KawasakiConditions M rs)
    (hsec : ∀ bs, IsSecant (prefixQuotient N rs) bs → IsSecant (prefixQuotient M rs) (pre ++ bs))
    (e : ∀ bs : List R, prefixQuotient M (pre ++ bs) ≃ₗ[R] prefixQuotient N bs) :
    KawasakiConditions N rs where
  isDSequence_reverse_prefixQuotient bs hbs :=
    ((e bs).isDSequence_congr _).1 (h.isDSequence_reverse_prefixQuotient _ (hsec bs hbs))
  torsionBy_pow_eq_torsionBySet bs hbs r hr m n hm hn :=
    ((quotientSMulTopCongr _ (e bs)).torsionBy_eq_torsionBySet_iff _ _).1
        (h.torsionBy_pow_eq_torsionBySet _ (hsec bs hbs) r hr m n hm hn)
  isSMulRegular_of_isSMulRegular_prefixQuotient bs b hbs hreg := by
    have hsec' : IsSecant (prefixQuotient M rs) ((pre ++ bs) ++ [b]) := by
      rw [List.append_assoc]
      exact hsec _ hbs
    obtain ⟨h₁, h₂⟩ := h.isSMulRegular_of_isSMulRegular_prefixQuotient (pre ++ bs) b hsec'
      (((prefixQuotient.congr rs (e bs)).isSMulRegular_congr b).2 hreg)
    refine ⟨((e bs).isSMulRegular_congr b).1 h₁, fun n hn ↦ ?_⟩
    exact ((quotientSMulTopCongr _ (e bs)).isSMulRegular_congr b).1 (h₂ n hn)

/-- Kawasaki's conditions are invariant under linear equivalence of modules. -/
theorem _root_.LinearEquiv.kawasakiConditions_iff (e : M ≃ₗ[R] N) {rs : List R} :
    KawasakiConditions M rs ↔ KawasakiConditions N rs :=
  ⟨fun h ↦ h.of_append_equiv (pre := [])
      (fun _ hbs ↦ (prefixQuotient.congr rs e).isSecant_iff.2 hbs)
      (fun bs ↦ prefixQuotient.congr bs e),
    fun h ↦ h.of_append_equiv (pre := [])
      (fun _ hbs ↦ (prefixQuotient.congr rs e).isSecant_iff.1 hbs)
      (fun bs ↦ prefixQuotient.congr bs e.symm)⟩

/-- **Robustness of Kawasaki's conditions** (Česnavičius, Remark 3.12). If `rs` satisfies
Kawasaki's conditions on `M` and `as` is secant for `M ⧸ (rs) M`, then `rs` satisfies Kawasaki's
conditions on `M ⧸ (as) M`. -/
theorem KawasakiConditions.prefixQuotient_of_isSecant {rs as : List R}
    (h : KawasakiConditions M rs) (has : IsSecant (prefixQuotient M rs) as) :
    KawasakiConditions (prefixQuotient M as) rs := by
  -- Dividing by `as` and by `rs` commute, so an auxiliary list `bs` for `M ⧸ (as) M` gives the
  -- auxiliary list `as ++ bs` for `M`.
  let swap :
      prefixQuotient (prefixQuotient M as) rs ≃ₗ[R] prefixQuotient (prefixQuotient M rs) as :=
    (prefixQuotient.appendEquiv M as rs).symm ≪≫ₗ
      prefixQuotient.equivOfPerm M List.perm_append_comm ≪≫ₗ prefixQuotient.appendEquiv M rs as
  exact h.of_append_equiv
    (fun bs hbs ↦ (isSecant_append_iff as bs).2 ⟨has, swap.isSecant_iff.1 hbs⟩)
    (prefixQuotient.appendEquiv M as)

/-- Clause (i) with the empty auxiliary list: if `rs` satisfies Kawasaki's conditions on `M`, then
the reversed list `rₛ, …, r₁` is a d-sequence on `M`. -/
theorem KawasakiConditions.isDSequence_reverse {rs : List R} (h : KawasakiConditions M rs) :
    IsDSequence M rs.reverse :=
  ((prefixQuotient.nilEquiv M).isDSequence_congr _).1
    (h.isDSequence_reverse_prefixQuotient [] .nil)

/-- Clause (iii) with a one-element auxiliary list: if `rs` satisfies Kawasaki's conditions on `M`
and `b` is secant and regular on the terminal quotient `M ⧸ (rs) M`, then `b` is regular on `M`. -/
theorem KawasakiConditions.isSMulRegular {rs : List R} (h : KawasakiConditions M rs) {b : R}
    (hb : IsSecant (prefixQuotient M rs) [b]) (hreg : IsSMulRegular (prefixQuotient M rs) b) :
    IsSMulRegular M b :=
  ((prefixQuotient.nilEquiv M).isSMulRegular_congr b).1
    (h.isSMulRegular_of_isSMulRegular_prefixQuotient [] b hb
      (((prefixQuotient.congr rs (prefixQuotient.nilEquiv M)).isSMulRegular_congr b).2 hreg)).1

/-- Clause (iii) with a one-element auxiliary list: if `rs` satisfies Kawasaki's conditions on `M`
and `b` is secant and regular on the terminal quotient `M ⧸ (rs) M`, then `b` is regular on
`M ⧸ I_sⁿ M` for every `n > 0`, where `I_s = TauCeti.prefixProduct rs rs.length`. -/
theorem KawasakiConditions.isSMulRegular_quotient_prefixProduct_pow {rs : List R}
    (h : KawasakiConditions M rs) {b : R} (hb : IsSecant (prefixQuotient M rs) [b])
    (hreg : IsSMulRegular (prefixQuotient M rs) b) {n : ℕ} (hn : 0 < n) :
    IsSMulRegular (M ⧸ (prefixProduct rs rs.length ^ n • ⊤ : Submodule R M)) b :=
  ((quotientSMulTopCongr _ (prefixQuotient.nilEquiv M)).isSMulRegular_congr b).1
    ((h.isSMulRegular_of_isSMulRegular_prefixQuotient [] b hb
      (((prefixQuotient.congr rs (prefixQuotient.nilEquiv M)).isSMulRegular_congr b).2
        hreg)).2 n hn)

variable (M) in
/-- The empty list satisfies Kawasaki's conditions on every module: the empty list is a
d-sequence, clause (ii) is vacuous, and in clause (iii) the quotient by `I₀ⁿ = R` is zero. -/
@[simp]
theorem kawasakiConditions_nil : KawasakiConditions M ([] : List R) where
  isDSequence_reverse_prefixQuotient _ _ := isDSequence_nil _
  torsionBy_pow_eq_torsionBySet _ _ r hr := by simp at hr
  isSMulRegular_of_isSMulRegular_prefixQuotient bs b _ hreg := by
    refine ⟨((prefixQuotient.nilEquiv _).isSMulRegular_congr b).1 hreg, fun n _ ↦ ?_⟩
    have : Subsingleton (prefixQuotient M bs ⧸
        (prefixProduct ([] : List R) ([] : List R).length ^ n • ⊤ :
          Submodule R (prefixQuotient M bs))) := by
      simp [Ideal.top_pow]
    exact Function.injective_of_subsingleton _

/-- Every list satisfies Kawasaki's conditions on the zero module: all the quotients involved are
zero, and only the empty auxiliary list is secant. -/
theorem KawasakiConditions.of_subsingleton [Subsingleton M] (rs : List R) :
    KawasakiConditions M rs where
  isDSequence_reverse_prefixQuotient _ _ := .of_subsingleton _
  torsionBy_pow_eq_torsionBySet _ _ _ _ _ _ _ _ := Subsingleton.elim _ _
  isSMulRegular_of_isSMulRegular_prefixQuotient bs b hbs _ := by
    simpa using isSecant_iff_eq_nil.1 hbs

section Finite

variable [Module.Finite R M]

/-- When the terminal quotient `M ⧸ (rs) M` has support of dimension at most zero, only the empty
auxiliary list is secant for it. Kawasaki's conditions then say exactly that the reversed list is
a d-sequence on `M` and that, for the last entry `r` of `rs` and all `m, n > 0`, the `rᵐ`-torsion
and the `(rs)`-torsion of `M ⧸ I_{s-1}ⁿ M` coincide. -/
theorem kawasakiConditions_iff_of_supportDim_nonpos {rs : List R}
    (hrs : supportDim R (prefixQuotient M rs) ≤ 0) :
    KawasakiConditions M rs ↔ IsDSequence M rs.reverse ∧
      ∀ r : R, rs.getLast? = some r → ∀ m n : ℕ, 0 < m → 0 < n →
        torsionBy R (M ⧸ (prefixProduct rs (rs.length - 1) ^ n • ⊤ : Submodule R M)) (r ^ m) =
          torsionBySet R (M ⧸ (prefixProduct rs (rs.length - 1) ^ n • ⊤ : Submodule R M))
            (Ideal.ofList rs) := by
  -- The quotient of `M ⧸ () M` by `J` is the quotient of `M` by `J`.
  let e (J : Ideal R) := quotientSMulTopCongr J (prefixQuotient.nilEquiv M)
  refine ⟨fun h ↦ ⟨h.isDSequence_reverse, fun r hr m n hm hn ↦
      ((e _).torsionBy_eq_torsionBySet_iff _ _).1
        (h.torsionBy_pow_eq_torsionBySet [] .nil r hr m n hm hn)⟩, fun ⟨hd, ht⟩ ↦ ?_⟩
  refine ⟨fun as has ↦ ?_, fun as has r hr m n hm hn ↦ ?_, fun bs b hbs _ ↦ ?_⟩
  · obtain rfl := has.eq_nil_of_supportDim_nonpos hrs
    exact ((prefixQuotient.nilEquiv M).isDSequence_congr _).2 hd
  · obtain rfl := has.eq_nil_of_supportDim_nonpos hrs
    exact ((e _).torsionBy_eq_torsionBySet_iff _ _).2 (ht r hr m n hm hn)
  · simpa using hbs.eq_nil_of_supportDim_nonpos hrs

/-- When `M ⧸ r M` has support of dimension at most zero, the list `[r]` satisfies Kawasaki's
conditions on `M` exactly when multiplication by `r` is injective on `r M`. -/
theorem kawasakiConditions_singleton_iff_of_supportDim_nonpos {r : R}
    (hr : supportDim R (prefixQuotient M [r]) ≤ 0) :
    KawasakiConditions M [r] ↔ ∀ x : M, r • r • x = 0 → r • x = 0 := by
  rw [kawasakiConditions_iff_of_supportDim_nonpos hr, List.reverse_singleton,
    isDSequence_singleton_iff, and_iff_left_iff_imp]
  exact fun _ _ _ _ n _ _ ↦ torsionBy_eq_torsionBySet_of_length_le_one le_rfl n _ _

end Finite

end TauCeti
