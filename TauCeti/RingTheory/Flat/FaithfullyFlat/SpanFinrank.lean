/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.SpanRank
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Defs
import Mathlib.Algebra.Module.SpanRankOperations
import Mathlib.RingTheory.Finiteness.Descent
import TauCeti.RingTheory.Ideal.TensorProduct
import TauCeti.RingTheory.Spectrum.Prime.FiberDimension

/-!
# Minimal numbers of generators along faithfully flat extensions of local rings

Let `R` be a local ring and `S` a faithfully flat `R`-algebra, for instance a flat local
homomorphism `R → S` of local rings. Then an `R`-module `M` and its base change `S ⊗[R] M` have the
same `Submodule.spanFinrank`, and so do an ideal `I` of `R` and its extension `I S`, which is
`S ⊗[R] I` by flatness (`Ideal.liftBaseChange_idealMap_bijective`). Here `spanFinrank` is the
minimal number of generators of a finitely generated module, and `0` for a module that is not
finitely generated.

For finitely generated `M`, flatness plays no role: it is enough that `𝔪_R S ≠ S`, as for a local
homomorphism `R → S` of local rings. Images of generators of `M` generate `S ⊗[R] M`. Conversely,
let `K` be the residue field of `S` at a maximal ideal containing `𝔪_R S`. By Nakayama's lemma
(`Module.spanFinrank_top_eq_finrank_tensorProduct`), the minimal number of generators of `M` is the
dimension of `K ⊗[R] M = K ⊗[S] (S ⊗[R] M)`, which is at most the minimal number of generators of
`S ⊗[R] M`. Faithful flatness implies `𝔪_R S ≠ S`, and also that `S ⊗[R] M` is not finitely
generated when `M` is not, so that both `spanFinrank` values are then `0`.

The statement for ideals does need flatness, even for finitely generated ideals, because `S ⊗[R] I`
and `I S` differ in general: for `R = ℤ₍₂₎`, `S = ℤ/2` and `I = (2)`, the ideal `I S` is zero.

## Main results

* `TauCeti.Module.spanFinrank_top_tensorProduct_of_map_maximalIdeal_ne_top`: a finite module over a
  local ring `R` and its base change to an `R`-algebra `S` with `𝔪_R S ≠ S` have the same minimal
  number of generators.
* `TauCeti.Module.spanFinrank_top_tensorProduct_of_faithfullyFlat`: a module over a local ring `R`
  and its base change to a faithfully flat `R`-algebra have the same `spanFinrank`.
* `Ideal.spanFinrank_map_eq_of_faithfullyFlat`: an ideal of a local ring `R` and its extension to a
  faithfully flat `R`-algebra have the same `spanFinrank`.
-/

public section

open IsLocalRing TensorProduct

variable {R : Type*} (S : Type*) [CommRing R] [IsLocalRing R]

/-- A finite module `M` over a local ring `R` and its base change to an `R`-algebra `S` with
`𝔪_R S ≠ S` have the same minimal number of generators. The hypothesis holds for every local
homomorphism `R → S` of local rings, flat or not. -/
theorem TauCeti.Module.spanFinrank_top_tensorProduct_of_map_maximalIdeal_ne_top [CommSemiring S]
    [Algebra R S] (h : (maximalIdeal R).map (algebraMap R S) ≠ ⊤) (M : Type*) [AddCommMonoid M]
    [Module R M] [Module.Finite R M] :
    (⊤ : Submodule S (S ⊗[R] M)).spanFinrank = (⊤ : Submodule R M).spanFinrank := by
  let : CommRing S := (algebraMap R S).commSemiringToCommRing
  let : AddCommGroup M := Module.addCommMonoidToAddCommGroup R
  refine le_antisymm ?_ ?_
  · rw [← Submodule.baseChange_top]
    exact Module.Finite.fg_top.spanFinrank_baseChange_le
  -- Compare the fibres at the residue field of a maximal ideal of `S` containing `𝔪_R S`.
  obtain ⟨n, _, hn⟩ := Ideal.exists_le_maximal _ h
  let : Field (S ⧸ n) := Ideal.Quotient.field n
  have : IsLocalHom (algebraMap R (S ⧸ n)) := ⟨fun r hr ↦ by_contra fun h ↦ hr.ne_zero <|
    Ideal.Quotient.eq_zero_iff_mem.2 (hn (Ideal.mem_map_of_mem _ ((mem_maximalIdeal r).2 h)))⟩
  rw [Module.spanFinrank_top_eq_finrank_tensorProduct M (S ⧸ n),
    ← (AlgebraTensorModule.cancelBaseChange R S (S ⧸ n) (S ⧸ n) M).finrank_eq,
    Module.finrank_eq_spanFinrank_of_free, ← Submodule.baseChange_top]
  exact Module.Finite.fg_top.spanFinrank_baseChange_le

variable [CommRing S] [Algebra R S] [Module.FaithfullyFlat R S]

/-- A module `M` over a local ring `R` and its base change to a faithfully flat `R`-algebra `S` have
the same `Submodule.spanFinrank`: the minimal number of generators if `M` is finitely generated, and
`0` otherwise. For finitely generated `M`, see
`TauCeti.Module.spanFinrank_top_tensorProduct_of_map_maximalIdeal_ne_top`, which does not assume
flatness. -/
theorem TauCeti.Module.spanFinrank_top_tensorProduct_of_faithfullyFlat (M : Type*) [AddCommMonoid M]
    [Module R M] :
    (⊤ : Submodule S (S ⊗[R] M)).spanFinrank = (⊤ : Submodule R M).spanFinrank := by
  by_cases hM : Module.Finite R M
  · refine spanFinrank_top_tensorProduct_of_map_maximalIdeal_ne_top S (fun h ↦ ?_) M
    apply (maximalIdeal.isMaximal R).ne_top
    rw [← Ideal.comap_map_eq_self_of_faithfullyFlat (B := S) (maximalIdeal R), h, Ideal.comap_top]
  · let : AddCommGroup M := Module.addCommMonoidToAddCommGroup R
    have hS : ¬ Module.Finite S (S ⊗[R] M) := fun _ ↦
      hM (.of_finite_tensorProduct_of_faithfullyFlat S)
    rw [Submodule.spanFinrank_of_not_fg fun h ↦ hM ⟨h⟩,
      Submodule.spanFinrank_of_not_fg fun h ↦ hS ⟨h⟩]

/-- An ideal of a local ring `R` and its extension to a faithfully flat `R`-algebra `S` have the
same `Submodule.spanFinrank`: the minimal number of generators if `I` is finitely generated, and `0`
otherwise. Flatness is needed even for finitely generated `I`: for `R = ℤ₍₂₎`, `S = ℤ/2` and
`I = (2)`, the ideal `I S` is zero. -/
theorem Ideal.spanFinrank_map_eq_of_faithfullyFlat (I : Ideal R) :
    (I.map (algebraMap R S)).spanFinrank = I.spanFinrank := by
  let e := LinearEquiv.ofBijective _ (I.liftBaseChange_idealMap_bijective S)
  rw [← Submodule.spanFinrank_top I,
    ← TauCeti.Module.spanFinrank_top_tensorProduct_of_faithfullyFlat S I,
    ← Submodule.spanFinrank_map_eq_of_injective e.toLinearMap e.injective, Submodule.map_top,
    LinearEquiv.range, Submodule.spanFinrank_top]
