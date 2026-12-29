/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Taylor.PrimeToP
public import TauCeti.RingTheory.Polynomial.Cyclotomic.Reexpansion
public import TauCeti.RingTheory.Polynomial.Cyclotomic.TaylorProduct
import TauCeti.RingTheory.AdjoinRoot.Basic
import TauCeti.RingTheory.PowerSeries.Basic

/-!
# Taylor families glued along the `p`-power chains of cyclotomic orders

Let `p` be a prime, `B` a `p`-adically complete and separated ring, and `φ` a ring endomorphism of
`B`. For an order `m ≥ 1` write `A_m(B) = B[X]/(Φ_m)`, with root `ζ_m`. This file studies the
families `(f_m)` of power series `f_m ∈ A_m(B)⟦x⟧`, `x = q - ζ_m`, which satisfy

`f_m(x + ζ_{pm} - ζ_m) = φ(f_{pm}(x))` in `A_{pm}(B)⟦x⟧`, for every `m ≥ 1`.

They form the ring `TauCeti.padicHabiroRing p φ`. When `B` is the `p`-adic completion of an étale
`ℤ`-algebra `R` and `φ` is its Frobenius, these are the gluing equations at `p` of the arithmetic
Habiro ring of `R`.

The equations link the orders of each chain `m, p m, p² m, …` with `p ∤ m`, and no others. If `φ`
is bijective, the component `f_m` at the start of the chain is arbitrary and determines the rest:
`φ ^ k (f_{p ^ k m})` is the re-expansion of `f_m` around `ζ_{p ^ k m}`, in a single step
(`TauCeti.padicHabiroRing.map_pow_apply_eq_adicTaylorAlgHom`). So restriction to the orders prime to
`p` is an isomorphism onto the *local Habiro ring* `∏_{p ∤ m} A_m(B)⟦x⟧`, with no condition
between its factors (`TauCeti.padicHabiroRing.toLocalEquiv`).

The endomorphism can be removed from the equations. Applying `φ ^ v_p(m)` to the component of order
`m` turns a family glued along `φ` into a family glued along the identity, and for injective `φ` a
family is glued along `φ` exactly when its twist is glued along the identity
(`TauCeti.padicTwist_mem_padicHabiroRing_iff`). The exponent is `v_p(m)`, and not its negative,
because `φ` is applied to the component of larger order.

The families glued along the identity are the Taylor families of the elements of the completion of
`B[q]` at all cyclotomic polynomials (`TauCeti.mem_padicHabiroRing_id_iff_exists_taylorAt`). In
particular, series which are glued along a single chain are the expansions of an element whose
expansions at all other orders vanish (`TauCeti.exists_taylorAt_eq_of_chain`).

If `φ` is bijective, a glued family whose component of order `n` has constant coefficient zero is
`Φ_n(q)` times a glued family (`TauCeti.padicHabiroRing.exists_eq_eval_cyclotomic_mul`). Here `q`
is the family with component `ζ_m + x` in order `m`. After untwisting this is the corresponding
statement for the completion of `B[q]` at all cyclotomic polynomials.

## Main definitions

* `TauCeti.padicHabiroRing p φ`: the ring of families glued along `φ`.
* `TauCeti.LocalHabiroRing B p`: the product `∏_{p ∤ m} A_m(B)⟦x⟧`.
* `TauCeti.padicHabiroRing.toLocal`: restriction to the orders prime to `p`.
* `TauCeti.padicHabiroRing.toLocalEquiv`: this restriction as a ring isomorphism, for bijective `φ`.
* `TauCeti.TaylorProduct.padicTwist p φ`: the twist by `φ ^ v_p(m)` in order `m`.
* `TauCeti.padicHabiroRing.untwist`, `TauCeti.padicHabiroRing.untwistEquiv`: the twist as a map from
  the families glued along `φ` to those glued along the identity.
* `TauCeti.padicHabiroRing.map`, `TauCeti.LocalHabiroRing.map`: change of coefficients.

## References

* S. Garoufalidis, P. Scholze, C. Wheeler and D. Zagier, *The Habiro ring of a number field*,
  arXiv:2412.04241v2 (2025), (14)–(15), p. 7, and Proposition 5.3, p. 65.
* F. Wagner, *q-Hodge filtrations, Habiro cohomology, and ku*, PhD thesis, Lemma 2.12, pp. 31–32.
-/

public section

open Polynomial AdjoinRoot Ideal

namespace TauCeti

section Local

variable (B : Type*) [CommRing B] (p : ℕ)

/-- The **local Habiro ring** `∏_{p ∤ m} A_m(B)⟦x⟧`, the product over the positive orders `m` not
divisible by `p` of the power series rings over the full cyclotomic algebras
`A_m(B) = B[X]/(Φ_m)`. -/
abbrev LocalHabiroRing :=
  ∀ m : {m : ℕ+ // ¬p ∣ (m : ℕ)}, PowerSeries (AdjoinRoot (cyclotomic (m : ℕ) B))

namespace LocalHabiroRing

/-- The local Habiro ring of the zero ring is zero. For the `p`-adic completion `B` of a ring in
which `p` is invertible, this says that there is nothing at `p`. -/
instance [Subsingleton B] : Subsingleton (LocalHabiroRing B p) :=
  Module.subsingleton B _

variable {B} {C D : Type*} [CommRing C] [CommRing D]

/-- The ring homomorphism between local Habiro rings which applies `g : B →+* C` to all
coefficients. -/
noncomputable def map (g : B →+* C) : LocalHabiroRing B p →+* LocalHabiroRing C p :=
  RingHom.pi fun m ↦ (PowerSeries.map
    (AdjoinRoot.map g _ _ (map_cyclotomic (m : ℕ) g).symm.dvd)).comp (Pi.evalRingHom _ m)

variable {p}

@[simp]
theorem map_apply (g : B →+* C) (s : LocalHabiroRing B p) (m : {m : ℕ+ // ¬p ∣ (m : ℕ)}) :
    map p g s m = PowerSeries.map
      (AdjoinRoot.map g _ _ (map_cyclotomic (m : ℕ) g).symm.dvd) (s m) := by
  simp [map]

@[simp]
theorem map_id : map p (RingHom.id B) = RingHom.id (LocalHabiroRing B p) :=
  RingHom.ext fun s ↦ funext fun m ↦ by
    have h : AdjoinRoot.map (RingHom.id B) _ _ (map_cyclotomic (m : ℕ) (RingHom.id B)).symm.dvd =
        RingHom.id _ := AdjoinRoot.ringHom_ext (RingHom.ext fun b ↦ by simp) (by simp)
    simp [h]

/-- Successive changes of coefficients compose. -/
theorem map_comp (g : C →+* D) (g' : B →+* C) : map p (g.comp g') = (map p g).comp (map p g') :=
  RingHom.ext fun s ↦ funext fun m ↦ PowerSeries.ext fun k ↦ by
    simpa using (RingHom.congr_fun (AdjoinRoot.map_comp_map g' g _ _ _
      (map_cyclotomic (m : ℕ) g').symm.dvd (map_cyclotomic (m : ℕ) g).symm.dvd) _).symm

/-- Successive changes of coefficients compose, elementwise. -/
@[simp]
theorem map_map (g : C →+* D) (g' : B →+* C) (s : LocalHabiroRing B p) :
    map p g (map p g' s) = map p (g.comp g') s :=
  (RingHom.congr_fun (map_comp g g') s).symm

end LocalHabiroRing

end Local

namespace TaylorProduct

variable {B : Type*} [CommRing B] (p : ℕ)

/-- The **`p`-adic twist** of Taylor families by a ring endomorphism `φ` of `B`: it applies
`φ ^ v_p(m)` to the coefficients of the component of order `m`. -/
noncomputable def padicTwist (φ : B →+* B) : TaylorProduct B →+* TaylorProduct B :=
  RingHom.pi fun m ↦ (Pi.evalRingHom _ m).comp (map (φ ^ (m : ℕ).factorization p))

variable {p}

@[simp]
theorem padicTwist_apply (φ : B →+* B) (f : TaylorProduct B) (m : ℕ+) :
    padicTwist p φ f m = map (φ ^ (m : ℕ).factorization p) f m := by
  simp [padicTwist]

/-- The twist does not change the components of order prime to `p`. -/
theorem padicTwist_apply_of_not_dvd (φ : B →+* B) (f : TaylorProduct B) {m : ℕ+}
    (hm : ¬p ∣ (m : ℕ)) : padicTwist p φ f m = f m := by
  rw [padicTwist_apply, Nat.factorization_eq_zero_of_not_dvd hm, pow_zero, RingHom.one_def, map_id,
    RingHom.id_apply]

/-- The reduced coordinates of the twist are those of the family, moved by `φ ^ v_p(m)`. -/
@[simp]
theorem coord_padicTwist (φ : B →+* B) (m : ℕ+) (k j : ℕ) (f : TaylorProduct B) :
    coord m k j (padicTwist p φ f) = (φ ^ (m : ℕ).factorization p) (coord m k j f) := by
  rw [← coord_map, coord_apply, coord_apply, padicTwist_apply]

/-- The twist preserves the weighted Taylor filtration. -/
theorem padicTwist_mem_weightIdeal (φ : B →+* B) {N : ℕ} {f : TaylorProduct B}
    (hf : f ∈ weightIdeal B N) : padicTwist p φ f ∈ weightIdeal B N :=
  mem_weightIdeal_iff_coord_eq_zero.2 fun m k j hk hj ↦ by
    rw [coord_padicTwist, mem_weightIdeal_iff_coord_eq_zero.1 hf m k j hk hj, map_zero]

/-- The twist by an injective endomorphism reflects the weighted Taylor filtration. -/
theorem padicTwist_mem_weightIdeal_iff {φ : B →+* B} (hφ : Function.Injective φ) {N : ℕ}
    {f : TaylorProduct B} : padicTwist p φ f ∈ weightIdeal B N ↔ f ∈ weightIdeal B N := by
  simp only [mem_weightIdeal_iff_coord_eq_zero, coord_padicTwist]
  refine forall₅_congr fun m k j _ _ ↦ map_eq_zero_iff _ ?_
  rw [RingHom.coe_pow]
  exact hφ.iterate _

/-- The twist by a bijective endomorphism is bijective. -/
theorem padicTwist_bijective {φ : B →+* B} (hφ : Function.Bijective φ) :
    Function.Bijective (padicTwist p φ) := by
  let e : B ≃+* B := .ofBijective φ hφ
  have key (ψ χ : B →+* B) (h : ψ.comp χ = RingHom.id B) (f : TaylorProduct B) :
      padicTwist p ψ (padicTwist p χ f) = f := by
    refine ext_coord fun m k j _ ↦ ?_
    have h' : Function.LeftInverse ψ χ := RingHom.congr_fun h
    rw [coord_padicTwist, coord_padicTwist, RingHom.coe_pow, RingHom.coe_pow]
    exact h'.iterate _ _
  exact Function.bijective_iff_has_inverse.2 ⟨padicTwist p (e.symm : B →+* B),
    key _ _ (RingHom.ext e.symm_apply_apply), key _ _ (RingHom.ext e.apply_symm_apply)⟩

/-- The twist commutes with the change of variable between the additive and the multiplicative
coordinates. -/
theorem padicTwist_multiplicativeCoordinates (φ : B →+* B) (f : TaylorProduct B) :
    padicTwist p φ (multiplicativeCoordinates B f) =
      multiplicativeCoordinates B (padicTwist p φ f) := by
  funext m
  rw [padicTwist_apply, map_multiplicativeCoordinates, multiplicativeCoordinates_apply,
    multiplicativeCoordinates_apply, padicTwist_apply]

/-- The twist by the identity is the identity. -/
@[simp]
theorem padicTwist_id : padicTwist p (RingHom.id B) = RingHom.id (TaylorProduct B) :=
  RingHom.ext fun f ↦ funext fun m ↦ by
    rw [padicTwist_apply, ← RingHom.one_def, one_pow, RingHom.one_def, map_id]

end TaylorProduct

variable {B : Type*} [CommRing B] (p : ℕ) [hp : Fact p.Prime] [IsAdicComplete (span {(p : B)}) B]

/-- The ring of **Taylor families glued along `φ`**, for a ring endomorphism `φ` of a `p`-adically
complete ring `B`: the families `(f_m)` in `∏_m A_m(B)⟦x⟧` such that for every edge
`m → n = p * m` the re-expansion of `f_m` around `ζ_n` is the image of `f_n` under `φ`.
See `mem_padicHabiroRing_iff`. -/
noncomputable def padicHabiroRing (φ : B →+* B) : Subring (TaylorProduct B) :=
  ⨅ (m : ℕ+) (n : ℕ+) (h : (n : ℕ) = p * m),
    RingHom.eqLocus ((cyclotomicReexpand B p h).toRingHom.comp (Pi.evalRingHom _ m))
      ((Pi.evalRingHom _ n).comp (TaylorProduct.map φ))

variable {p} {φ : B →+* B}

/-- A family is glued along `φ` exactly when for every edge `m → n = p * m` the re-expansion of its
component of order `m` is the image under `φ` of its component of order `n`. -/
theorem mem_padicHabiroRing_iff {f : TaylorProduct B} :
    f ∈ padicHabiroRing p φ ↔ ∀ ⦃m n : ℕ+⦄ (h : (n : ℕ) = p * m),
      cyclotomicReexpand B p h (f m) = TaylorProduct.map φ f n := by
  simp only [padicHabiroRing, Subring.mem_iInf, RingHom.mem_eqLocus, RingHom.comp_apply,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Pi.evalRingHom_apply]

/-- **Functoriality in the coefficients.** A ring homomorphism `g : B →+* C` that intertwines `φ`
with `ψ` carries families glued along `φ` to families glued along `ψ`. -/
theorem map_mem_padicHabiroRing {C : Type*} [CommRing C] [IsAdicComplete (span {(p : C)}) C]
    {ψ : C →+* C} {g : B →+* C} (hg : ψ.comp g = g.comp φ) {f : TaylorProduct B}
    (hf : f ∈ padicHabiroRing p φ) : TaylorProduct.map g f ∈ padicHabiroRing p ψ := by
  rw [mem_padicHabiroRing_iff] at hf ⊢
  intro m n h
  rw [TaylorProduct.map_map, hg, ← TaylorProduct.map_map, TaylorProduct.map_apply g _ n, ← hf h,
    map_cyclotomicReexpand, TaylorProduct.map_apply]

/-- **Families glued along the identity.** They are the families of Taylor expansions at the roots
`ζ_m` of the elements of the completion of `B[q]` at all cyclotomic polynomials. -/
theorem mem_padicHabiroRing_id_iff_exists_taylorAt {f : TaylorProduct B} :
    f ∈ padicHabiroRing p (RingHom.id B) ↔ ∃ x : CycloCompletion B {n | 0 < n},
      ∀ m : ℕ+, CycloCompletion.taylorAt m.pos _ (aeval_root_cyclotomic B B m) x = f m := by
  rw [mem_padicHabiroRing_iff, TaylorProduct.map_id, RingHom.id_apply]
  exact (CycloCompletion.exists_forall_taylorAt_eq_iff_cyclotomicReexpand p).symm

omit hp [IsAdicComplete (span {(p : B)}) B] in
/-- The orders `p ^ v * d` are closed under multiplication and division by `p`, if `p ∤ d`. -/
theorem exists_eq_pow_mul_iff {d m n : ℕ+} (hd : ¬p ∣ (d : ℕ)) (hn : (n : ℕ) = p * m) :
    (∃ v, (n : ℕ) = p ^ v * d) ↔ ∃ v, (m : ℕ) = p ^ v * d := by
  have hp : 0 < p := Nat.pos_of_ne_zero fun h ↦ n.ne_zero (by rw [hn, h, zero_mul])
  constructor
  · rintro ⟨_ | v, hv⟩
    · exact absurd ⟨m, by rw [← hn, hv, pow_zero, one_mul]⟩ hd
    · exact ⟨v, Nat.eq_of_mul_eq_mul_left hp (by rw [← hn, hv, pow_succ', mul_assoc])⟩
  · rintro ⟨v, hv⟩
    exact ⟨v + 1, by rw [hn, hv, pow_succ', mul_assoc]⟩

/-- **Families glued along one chain.** Let `F m`, for `m = p ^ v * d` with `p ∤ d`, be power
series that satisfy the untwisted gluing equations. They are the Taylor expansions of an element of
the full cyclotomic completion which vanishes at all other orders. -/
theorem exists_taylorAt_eq_of_chain {d : ℕ+} (hd : ¬p ∣ (d : ℕ))
    (F : ∀ m : ℕ+, PowerSeries (AdjoinRoot (cyclotomic (m : ℕ) B)))
    (hF : ∀ (v : ℕ) (m n : ℕ+), (m : ℕ) = p ^ v * d → ∀ hn : (n : ℕ) = p * m,
      cyclotomicReexpand B p hn (F m) = F n) :
    ∃ x : CycloCompletion B {n | 0 < n}, ∀ m : ℕ+,
      ((∃ v, (m : ℕ) = p ^ v * d) →
        CycloCompletion.taylorAt m.pos _ (aeval_root_cyclotomic B B m) x = F m) ∧
      ((¬∃ v, (m : ℕ) = p ^ v * d) →
        CycloCompletion.taylorAt m.pos _ (aeval_root_cyclotomic B B m) x = 0) := by
  classical
  obtain ⟨x, hx⟩ := (mem_padicHabiroRing_id_iff_exists_taylorAt (p := p)
    (f := fun m ↦ if ∃ v, (m : ℕ) = p ^ v * d then F m else 0)).1 <|
      mem_padicHabiroRing_iff.2 fun m n hn ↦ by
        rw [TaylorProduct.map_id, RingHom.id_apply]
        simp only [exists_eq_pow_mul_iff hd hn]
        split_ifs with h
        · exact hF _ m n h.choose_spec hn
        · exact map_zero _
  exact ⟨x, fun m ↦ ⟨fun h ↦ (hx m).trans (ite_eq_left h), fun h ↦ (hx m).trans (ite_eq_right h)⟩⟩

section Twist

open TaylorProduct

/-- Along an edge `m → n = p * m`, the twist of a family satisfies the untwisted gluing equation
exactly when `φ ^ v_p(m)` equalizes the two sides of the equation twisted by `φ`. -/
private theorem reexpand_padicTwist_eq_iff (f : TaylorProduct B) {m n : ℕ+}
    (h : (n : ℕ) = p * m) :
    cyclotomicReexpand B p h (padicTwist p φ f m) =
        TaylorProduct.map (RingHom.id B) (padicTwist p φ f) n ↔
      PowerSeries.map (AdjoinRoot.map (φ ^ (m : ℕ).factorization p) _ _
          (map_cyclotomic (n : ℕ) _).symm.dvd) (cyclotomicReexpand B p h (f m)) =
        PowerSeries.map (AdjoinRoot.map (φ ^ (m : ℕ).factorization p) _ _
          (map_cyclotomic (n : ℕ) _).symm.dvd) (TaylorProduct.map φ f n) := by
  have hv : (n : ℕ).factorization p = (m : ℕ).factorization p + 1 := by
    rw [h, Nat.factorization_mul hp.out.ne_zero m.ne_zero, add_apply,
      hp.out.factorization_self, add_comm]
  rw [TaylorProduct.map_id, RingHom.id_apply, padicTwist_apply, padicTwist_apply, hv, pow_succ,
    RingHom.mul_def, ← TaylorProduct.map_map, TaylorProduct.map_apply _ (TaylorProduct.map φ f),
    TaylorProduct.map_apply _ f, map_cyclotomicReexpand]

/-- The twist by `φ ^ v_p(m)` in order `m` carries families glued along `φ` to families glued along
the identity. -/
theorem padicTwist_mem_padicHabiroRing {f : TaylorProduct B} (hf : f ∈ padicHabiroRing p φ) :
    padicTwist p φ f ∈ padicHabiroRing p (RingHom.id B) := by
  rw [mem_padicHabiroRing_iff] at hf ⊢
  intro m n h
  rw [reexpand_padicTwist_eq_iff, hf h]

/-- **Untwisting the gluing equations.** For an injective endomorphism `φ`, a family is glued along
`φ` exactly when its twist by `φ ^ v_p(m)` in order `m` is glued along the identity. -/
theorem padicTwist_mem_padicHabiroRing_iff (hφ : Function.Injective φ) {f : TaylorProduct B} :
    padicTwist p φ f ∈ padicHabiroRing p (RingHom.id B) ↔ f ∈ padicHabiroRing p φ := by
  refine ⟨fun hf ↦ mem_padicHabiroRing_iff.mpr fun m n h ↦ ?_, padicTwist_mem_padicHabiroRing⟩
  have hφ' : Function.Injective (φ ^ (m : ℕ).factorization p) := by
    rw [RingHom.coe_pow]
    exact hφ.iterate _
  exact PowerSeries.map_injective _
    (AdjoinRoot.map_injective hφ' (cyclotomic.monic _ B) (map_cyclotomic (n : ℕ) _).symm)
    ((reexpand_padicTwist_eq_iff f h).mp (mem_padicHabiroRing_iff.mp hf h))

end Twist

namespace padicHabiroRing

/-- **The components of a chain.** In a family glued along `φ`, the image under `φ ^ k` of the
component of order `n = p ^ k * m` is the re-expansion of the component of order `m` around `ζ_n`:
its coefficients are transported to `A_n(B)`, and `x` is replaced by `x + (ζ_n - ζ_m)`. -/
theorem map_pow_apply_eq_adicTaylorAlgHom {f : TaylorProduct B} (hf : f ∈ padicHabiroRing p φ)
    {k : ℕ} {m n : ℕ+} (h : (n : ℕ) = p ^ k * m) :
    TaylorProduct.map (φ ^ k) f n =
      PowerSeries.adicTaylorAlgHom _
        (root_sub_cyclotomicTransition_root_mem_radical_of_eq_pow_mul B hp.out h)
        (PowerSeries.map (cyclotomicTransition B (Dvd.intro_left (p ^ k) h.symm) : _ →+* _)
          (f m)) := by
  induction k generalizing n with
  | zero =>
    obtain rfl : n = m := PNat.eq (by simpa using h)
    simp [RingHom.one_def, -TaylorProduct.map_apply]
  | succ k ih =>
    let l : ℕ+ := ⟨p ^ k * m, Nat.mul_pos (pow_pos hp.out.pos k) m.pos⟩
    have hl : (n : ℕ) = p * l := by rw [h, pow_succ', mul_assoc]; rfl
    rw [pow_succ, RingHom.mul_def, ← TaylorProduct.map_map, TaylorProduct.map_apply,
      ← mem_padicHabiroRing_iff.mp hf hl, map_cyclotomicReexpand, ← TaylorProduct.map_apply,
      ih (n := l) rfl, cyclotomicReexpand_adicTaylorAlgHom]

section ToLocal

variable (p φ) in
/-- Restriction of a family glued along `φ` to its components of order prime to `p`. -/
noncomputable def toLocal : padicHabiroRing p φ →+* LocalHabiroRing B p :=
  RingHom.pi fun m : {m : ℕ+ // ¬p ∣ (m : ℕ)} ↦
    (Pi.evalRingHom _ (m : ℕ+)).comp (padicHabiroRing p φ).subtype

@[simp]
theorem toLocal_apply (f : padicHabiroRing p φ) (m : {m : ℕ+ // ¬p ∣ (m : ℕ)}) :
    toLocal p φ f m = (f : TaylorProduct B) m :=
  (rfl)

/-- If `φ` is injective, a family glued along `φ` is determined by its components of order prime
to `p`. -/
theorem toLocal_injective (hφ : Function.Injective φ) : Function.Injective (toLocal p φ) := by
  intro f g hfg
  refine Subtype.ext (funext fun n ↦ ?_)
  induction n using PNat.strongInductionOn with | _ n ih => ?_
  by_cases hn : p ∣ (n : ℕ)
  · obtain ⟨m, hm⟩ := hn
    lift m to ℕ+ using Nat.pos_of_ne_zero fun h0 ↦ n.ne_zero (by rw [hm, h0, mul_zero])
    have hlt : m < n := by
      rw [← PNat.coe_lt_coe, hm]
      exact lt_mul_left m.pos hp.out.one_lt
    refine (TaylorProduct.map_apply_inj hφ).mp ?_
    rw [← mem_padicHabiroRing_iff.mp f.prop hm, ← mem_padicHabiroRing_iff.mp g.prop hm, ih m hlt]
  · simpa only [toLocal_apply] using congr($hfg ⟨n, hn⟩)

/-- The extension of a family of seeds of order prime to `p` along the `p`-power chains: a component
of order `n = p * m` is a preimage under `φ` of the re-expansion of the component of order `m`. -/
private noncomputable def extend (hφ : Function.Surjective φ) (s : LocalHabiroRing B p) :
    TaylorProduct B
  | n =>
    if h : p ∣ (n : ℕ) then
      let m : ℕ+ := ⟨n / p, Nat.div_pos (Nat.le_of_dvd n.pos h) hp.out.pos⟩
      have hm : (n : ℕ) = p * m := (Nat.mul_div_cancel' h).symm
      (PowerSeries.map_surjective _
        (AdjoinRoot.map_surjective hφ (map_cyclotomic (n : ℕ) φ).symm.dvd)
        (cyclotomicReexpand B p hm (extend hφ s m))).choose
    else s ⟨n, h⟩
termination_by n => (n : ℕ)
decreasing_by exact Nat.div_lt_self n.pos hp.out.one_lt

private theorem extend_apply (hφ : Function.Surjective φ) (s : LocalHabiroRing B p)
    (m : {m : ℕ+ // ¬p ∣ (m : ℕ)}) : extend hφ s m = s m := by
  rw [extend, dite_eq_right m.prop]

private theorem extend_mem (hφ : Function.Surjective φ) (s : LocalHabiroRing B p) :
    extend hφ s ∈ padicHabiroRing p φ := by
  rw [mem_padicHabiroRing_iff]
  intro m n h
  have hn : p ∣ (n : ℕ) := Dvd.intro _ h.symm
  obtain rfl : m = ⟨n / p, Nat.div_pos (Nat.le_of_dvd n.pos hn) hp.out.pos⟩ :=
    PNat.eq (Nat.div_eq_of_eq_mul_right hp.out.pos h).symm
  rw [TaylorProduct.map_apply, extend, dite_eq_left hn]
  exact (PowerSeries.map_surjective _
    (AdjoinRoot.map_surjective hφ (map_cyclotomic (n : ℕ) φ).symm.dvd) _).choose_spec.symm

/-- If `φ` is surjective, the components of order prime to `p` of a family glued along `φ` can be
prescribed arbitrarily. -/
theorem toLocal_surjective (hφ : Function.Surjective φ) : Function.Surjective (toLocal p φ) :=
  fun s ↦ ⟨⟨extend hφ s, extend_mem hφ s⟩, funext fun m ↦
    (toLocal_apply _ m).trans (extend_apply hφ s m)⟩

variable (p) in
/-- **Reconstruction from the prime-to-`p` orders.** For a bijective endomorphism `φ`, restriction
to the orders prime to `p` is an isomorphism from the ring of families glued along `φ` onto the
product `∏_{p ∤ m} A_m(B)⟦x⟧`. In order `p ^ k * m`, with `p ∤ m`, the inverse is the preimage
under `φ ^ k` of the re-expansion of the component of order `m`, see
`map_pow_toLocalEquiv_symm_apply`. -/
noncomputable def toLocalEquiv (hφ : Function.Bijective φ) :
    padicHabiroRing p φ ≃+* LocalHabiroRing B p :=
  RingEquiv.ofBijective (toLocal p φ) ⟨toLocal_injective hφ.1, toLocal_surjective hφ.2⟩

@[simp]
theorem toLocalEquiv_apply (hφ : Function.Bijective φ) (f : padicHabiroRing p φ) :
    toLocalEquiv p hφ f = toLocal p φ f :=
  (rfl)

/-- The reconstruction agrees with the given family in the orders prime to `p`. -/
@[simp]
theorem toLocalEquiv_symm_apply (hφ : Function.Bijective φ) (s : LocalHabiroRing B p)
    (m : {m : ℕ+ // ¬p ∣ (m : ℕ)}) :
    ((toLocalEquiv p hφ).symm s : TaylorProduct B) m = s m := by
  rw [← toLocal_apply, ← toLocalEquiv_apply hφ, RingEquiv.apply_symm_apply]

/-- **The component formula for the reconstruction.** For `p ∤ m`, the image under `φ ^ k` of the
component of order `n = p ^ k * m` is the re-expansion of the given component of order `m` around
`ζ_n`. -/
theorem map_pow_toLocalEquiv_symm_apply (hφ : Function.Bijective φ) (s : LocalHabiroRing B p)
    (m : {m : ℕ+ // ¬p ∣ (m : ℕ)}) {k : ℕ} {n : ℕ+} (h : (n : ℕ) = p ^ k * (m : ℕ+)) :
    TaylorProduct.map (φ ^ k) ((toLocalEquiv p hφ).symm s : TaylorProduct B) n =
      PowerSeries.adicTaylorAlgHom _
        (root_sub_cyclotomicTransition_root_mem_radical_of_eq_pow_mul B hp.out h)
        (PowerSeries.map (cyclotomicTransition B (Dvd.intro_left (p ^ k) h.symm) : _ →+* _)
          (s m)) := by
  rw [map_pow_apply_eq_adicTaylorAlgHom (Subtype.prop _) h, toLocalEquiv_symm_apply]

/-- **Reconstruction of a constant family.** The reconstruction from the constant family `a` in the
orders prime to `p` is constant in every order: in order `n = p ^ k * m`, with `p ∤ m`, it is the
`b` with `φ ^ k (b) = a`. -/
theorem toLocalEquiv_symm_algebraMap_apply (hφ : Function.Bijective φ) {a b : B} {k : ℕ}
    (hb : (φ ^ k) b = a) (m : {m : ℕ+ // ¬p ∣ (m : ℕ)}) {n : ℕ+}
    (h : (n : ℕ) = p ^ k * (m : ℕ+)) :
    ((toLocalEquiv p hφ).symm (algebraMap B _ a) : TaylorProduct B) n =
      algebraMap B (TaylorProduct B) b n := by
  have hφ' : Function.Injective (φ ^ k) := by
    rw [RingHom.coe_pow]
    exact hφ.injective.iterate _
  refine (TaylorProduct.map_apply_inj hφ').mp ?_
  rw [map_pow_toLocalEquiv_symm_apply hφ _ m h, TaylorProduct.map_algebraMap, hb]
  simp [PowerSeries.algebraMap_apply, AdjoinRoot.algebraMap_eq]

end ToLocal

section Untwist

variable (p φ) in
/-- **Untwisting.** The ring homomorphism from the families glued along `φ` to the families glued
along the identity which applies `φ ^ v_p(m)` to the component of order `m`. -/
noncomputable def untwist : padicHabiroRing p φ →+* padicHabiroRing p (RingHom.id B) :=
  (TaylorProduct.padicTwist p φ).restrict _ _ fun _ ↦ padicTwist_mem_padicHabiroRing

@[simp]
theorem coe_untwist (f : padicHabiroRing p φ) :
    (untwist p φ f : TaylorProduct B) = TaylorProduct.padicTwist p φ f :=
  (rfl)

/-- Untwisting does not change the components of order prime to `p`. -/
@[simp]
theorem toLocal_untwist (f : padicHabiroRing p φ) :
    toLocal p (RingHom.id B) (untwist p φ f) = toLocal p φ f :=
  funext fun m ↦ by
    rw [toLocal_apply, toLocal_apply, coe_untwist, TaylorProduct.padicTwist_apply_of_not_dvd _ _
      m.prop]

variable (p) in
/-- For a bijective endomorphism `φ`, untwisting is an isomorphism from the ring of families glued
along `φ` onto the ring of families glued along the identity. -/
noncomputable def untwistEquiv (hφ : Function.Bijective φ) :
    padicHabiroRing p φ ≃+* padicHabiroRing p (RingHom.id B) :=
  RingEquiv.ofBijective (untwist p φ) <| by
    refine (Function.Bijective.of_comp_iff' (f := toLocal p (RingHom.id B))
      ⟨toLocal_injective Function.injective_id, toLocal_surjective Function.surjective_id⟩ _).mp ?_
    convert (toLocalEquiv p hφ).bijective using 1
    exact funext toLocal_untwist

@[simp]
theorem untwistEquiv_apply (hφ : Function.Bijective φ) (f : padicHabiroRing p φ) :
    untwistEquiv p hφ f = untwist p φ f :=
  (rfl)

/-- The inverse of untwisting does not change the components of order prime to `p`. For bijective
`φ` this determines it, by `toLocal_injective`. -/
@[simp]
theorem toLocal_untwistEquiv_symm (hφ : Function.Bijective φ)
    (g : padicHabiroRing p (RingHom.id B)) :
    toLocal p φ ((untwistEquiv p hφ).symm g) = toLocal p (RingHom.id B) g := by
  rw [← toLocal_untwist, ← untwistEquiv_apply hφ, RingEquiv.apply_symm_apply]

end Untwist

section Map

variable {C : Type*} [CommRing C] [IsAdicComplete (span {(p : C)}) C] {ψ : C →+* C}

/-- The ring homomorphism from the families glued along `φ` to the families glued along `ψ` which
applies to all coefficients a ring homomorphism `g : B →+* C` with `ψ ∘ g = g ∘ φ`. -/
noncomputable def map (g : B →+* C) (hg : ψ.comp g = g.comp φ) :
    padicHabiroRing p φ →+* padicHabiroRing p ψ :=
  (TaylorProduct.map g).restrict _ _ fun _ ↦ map_mem_padicHabiroRing hg

@[simp]
theorem coe_map (g : B →+* C) (hg : ψ.comp g = g.comp φ) (f : padicHabiroRing p φ) :
    (map g hg f : TaylorProduct C) = TaylorProduct.map g f :=
  (rfl)

/-- Restriction to the orders prime to `p` commutes with change of coefficients. -/
theorem toLocal_map (g : B →+* C) (hg : ψ.comp g = g.comp φ) (f : padicHabiroRing p φ) :
    toLocal p ψ (map g hg f) = LocalHabiroRing.map p g (toLocal p φ f) :=
  funext fun m ↦ by simp

/-- Untwisting commutes with change of coefficients. -/
theorem untwist_map (g : B →+* C) (hg : ψ.comp g = g.comp φ) (f : padicHabiroRing p φ) :
    untwist p ψ (map g hg f) = map g (by simp) (untwist p φ f) :=
  toLocal_injective Function.injective_id <| by simp only [toLocal_untwist, toLocal_map]

/-- Reconstruction from the orders prime to `p` commutes with change of coefficients. -/
theorem map_toLocalEquiv_symm (hφ : Function.Bijective φ) (hψ : Function.Bijective ψ)
    (g : B →+* C) (hg : ψ.comp g = g.comp φ) (s : LocalHabiroRing B p) :
    map g hg ((toLocalEquiv p hφ).symm s) =
      (toLocalEquiv p hψ).symm (LocalHabiroRing.map p g s) := by
  rw [RingEquiv.eq_symm_apply, toLocalEquiv_apply, toLocal_map, ← toLocalEquiv_apply hφ,
    RingEquiv.apply_symm_apply]

/-- The inverse of untwisting commutes with change of coefficients. -/
theorem map_untwistEquiv_symm (hφ : Function.Bijective φ) (hψ : Function.Bijective ψ)
    (g : B →+* C) (hg : ψ.comp g = g.comp φ) (f : padicHabiroRing p (RingHom.id B)) :
    map g hg ((untwistEquiv p hφ).symm f) =
      (untwistEquiv p hψ).symm (map g (by simp) f) := by
  rw [RingEquiv.eq_symm_apply, untwistEquiv_apply, untwist_map, ← untwistEquiv_apply hφ,
    RingEquiv.apply_symm_apply]

@[simp]
theorem map_id : map (RingHom.id B) (by simp) = RingHom.id (padicHabiroRing p φ) :=
  RingHom.ext fun f ↦ Subtype.ext <| by simp

/-- Successive changes of coefficients compose. -/
@[simp]
theorem map_map {D : Type*} [CommRing D] [IsAdicComplete (span {(p : D)}) D] {χ : D →+* D}
    (g : C →+* D) (hg : χ.comp g = g.comp ψ) (g' : B →+* C) (hg' : ψ.comp g' = g'.comp φ)
    (f : padicHabiroRing p φ) :
    map g hg (map g' hg' f) =
      map (g.comp g') (by rw [← RingHom.comp_assoc, hg, RingHom.comp_assoc, hg',
        RingHom.comp_assoc]) f :=
  Subtype.ext <| by simp

end Map

section Cyclotomic

/-- **Division by `Φ_n(q)`.** Let `φ` be bijective. If the component of order `n` of a family glued
along `φ` has constant coefficient zero, the family is `Φ_n(q)` times a family glued along `φ`,
where `q` is the family with component `x + ζ_m` in order `m`. -/
theorem exists_eq_eval_cyclotomic_mul (hφ : Function.Bijective φ) {f : TaylorProduct B}
    (hf : f ∈ padicHabiroRing p φ) {n : ℕ+} (hn : PowerSeries.constantCoeff (f n) = 0) :
    ∃ g ∈ padicHabiroRing p φ, ∀ m : ℕ+, f m =
      (cyclotomic n _).eval (PowerSeries.X + PowerSeries.C (root (cyclotomic (m : ℕ) B))) *
        g m := by
  obtain ⟨x, hx⟩ := mem_padicHabiroRing_id_iff_exists_taylorAt.1 (padicTwist_mem_padicHabiroRing hf)
  -- `Φ_n` divides the element `x` of the twist of `f`, which vanishes at `ζ_n`.
  have hx0 : CycloCompletion.evalRoot (S := {n | 0 < n}) n.pos _
      (aeval_root_cyclotomic B B n) x = 0 := by
    rw [← CycloCompletion.constantCoeff_taylorAt, hx, TaylorProduct.padicTwist_apply,
      TaylorProduct.map_apply, PowerSeries.constantCoeff_map, hn, map_zero]
  obtain ⟨y, rfl⟩ := (CycloCompletion.evalRoot_root_eq_zero_iff_dvd _).1 hx0
  let g := (untwistEquiv p hφ).symm ⟨fun m ↦ CycloCompletion.taylorAt m.pos _
    (aeval_root_cyclotomic B B m) y,
      mem_padicHabiroRing_id_iff_exists_taylorAt.2 ⟨y, fun _ ↦ rfl⟩⟩
  refine ⟨g, g.property, fun m ↦ ?_⟩
  have hg : TaylorProduct.padicTwist p φ g m =
      CycloCompletion.taylorAt m.pos _ (aeval_root_cyclotomic B B m) y := by
    rw [← coe_untwist, ← untwistEquiv_apply hφ, RingEquiv.apply_symm_apply]
  have hφ' : Function.Injective (φ ^ (m : ℕ).factorization p) := by
    rw [RingHom.coe_pow]
    exact hφ.injective.iterate _
  refine PowerSeries.map_injective _ (AdjoinRoot.map_injective hφ' (cyclotomic.monic _ B)
    (map_cyclotomic (m : ℕ) _).symm) ?_
  have h := hx m
  rw [TaylorProduct.padicTwist_apply, TaylorProduct.map_apply] at h hg
  rw [← h, map_mul, map_mul, hg]
  simp [CycloCompletion.taylorAt_fromPoly, taylor_apply, coe_comp, ← cyclotomic.eval_apply]

end Cyclotomic

end padicHabiroRing

end TauCeti
