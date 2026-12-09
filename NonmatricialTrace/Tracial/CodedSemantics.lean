/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Modifications copyright (c) 2026 Rupert Levene. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick, Rupert Levene

This file is a modification of `MIPRE/Foundations/Tsirelson/UpperRE.lean` of MIPRE
(https://github.com/vidick/MIPRE-formalization, commit 5926bdff5db621f44682a101007ef2fe3ae8d970,
Apache 2.0). Changes: the decoding of coded certificates, the interpretation of coded polynomials,
the check, its soundness and completeness and the recursive enumerability are adapted to the
tracial certificates. The treatment of Alice words and the equation of the tracial value with the
commuting-operator value are new.
-/
module

public import MIPRE.Foundations.Tsirelson.UpperRE
public import NonmatricialTrace.Tracial.Realization
public import NonmatricialTrace.Tracial.CodedPoly
public import NonmatricialTrace.Tracial.Completion

@[expose] public section

/-!
# Decoding for synchronous tracial certificates

Both players' letters decode to entries of the same one-family PVM algebra.
Canonicalised words carry only Alice tags, so their decode is injective on
valid canonical inputs and the merged-coefficient dominance test is exactly the
semantic one. Arbitrary scalar-linear commutators and the ordinary normalisation
/ orthogonality ideal have separate decoders.

The main result is that the coded check `Coded.CheckTracialUpper` characterises
the thresholds above the synchronous tracial value, which via
`tracialConeValue_eq_commValue` is the commuting value of the synchronous game.

This file adapts `MIPRE/Foundations/Tsirelson/UpperRE.lean` to the tracial certificates. The
decoding of coded certificates, the check and its soundness and completeness follow the structure
of that file.
-/

noncomputable section

namespace NonmatricialTrace.Tracial

open MIPRE MIPRE.Tsirelson

namespace Tsirelson

open NCPoly ComplexConjugate
open MIPRE.ValueApprox
open HaltingGameValue (GameData)
open Coded (Letter CPoly ValidLetter ValidWord ValidCPoly ValidOptLetter
  ValidSyncRel ValidSyncOptLetter TrCert SyncRelIdx SyncIdeal SyncComm cadd cneg cscale
  cmul cstar cconst cword cletter coeffRaw ValidTrCert optPoly aliceNorm syncOrthPoly
  CheckTracialUpper IsDominant sosSum syncIdealSum syncCommSum trCertR trCertRh Wint
  syncRelPoly commutatorCPoly)

variable {nX nA : ℕ}

/-- The one-family generator alphabet of a described synchronous game. -/
abbrev FinSyncGen (nX nA : ℕ) := SyncGen (Fin (nX + 1)) (Fin (nA + 1))

/-- Its normalisation and orthogonality relations. -/
abbrev FinSyncRels (nX nA : ℕ) : Set (NCPoly (FinSyncGen nX nA)) :=
  syncRels (Fin (nX + 1)) (Fin (nA + 1))

/-- A letter is canonically tagged if it is on the first-player side. -/
def IsAliceLetter (l : Letter) : Prop := ∃ p : ℕ × ℕ, l = Sum.inl p

/-- Every letter of a word is on the first-player side. -/
def IsAliceWord (w : List Letter) : Prop := ∀ l ∈ w, IsAliceLetter l

/-- Despite coding letters for either player, decoding identifies both of them
with the unique synchronous PVM entry. -/
def decodeSyncLetter (nX nA : ℕ) : Letter → FinSyncGen nX nA
  | Sum.inl t => Sum.inl (finOf nX t.1, finOf nA t.2)
  | Sum.inr t => Sum.inl (finOf nX t.1, finOf nA t.2)

/-- Every semantic one-family generator is canonically Alice-tagged. -/
def encodeSyncLetter : FinSyncGen nX nA → Letter
  | Sum.inl t => Sum.inl ((t.1 : ℕ), (t.2 : ℕ))
  | Sum.inr t => t.1.elim

/-- Decoding inverts generator encoding. -/
@[simp] theorem decodeSyncLetter_encodeSyncLetter (g : FinSyncGen nX nA) :
    decodeSyncLetter nX nA (encodeSyncLetter g) = g := by
  rcases g with ⟨x, a⟩ | ⟨y, b⟩
  · simp [decodeSyncLetter, encodeSyncLetter]
  · exact y.elim

/-- Encoding inverts decoding on valid canonical letters. -/
theorem encodeSyncLetter_decodeSyncLetter {l : Letter} (h : ValidLetter nX nA l)
    (ha : IsAliceLetter l) :
    encodeSyncLetter (decodeSyncLetter nX nA l) = l := by
  obtain ⟨⟨x, a⟩, rfl⟩ := ha
  simp only [Coded.validLetter_inl] at h
  simp [decodeSyncLetter, encodeSyncLetter, val_finOf h.1, val_finOf h.2]

/-- Encoded letters remain valid. -/
theorem validSyncLetter_encode (g : FinSyncGen nX nA) : ValidLetter nX nA (encodeSyncLetter g) := by
  rcases g with ⟨x, a⟩ | ⟨y, b⟩
  · simp only [encodeSyncLetter, Coded.validLetter_inl]
    omega
  · exact y.elim

/-- Decoding a list of letters as a free-monoid word. -/
def decodeSyncWord (nX nA : ℕ) (w : List Letter) : FreeMonoid (FinSyncGen nX nA) :=
  FreeMonoid.ofList (w.map (decodeSyncLetter nX nA))

/-- Encoding a free-monoid word in canonical form. -/
def encodeSyncWord (u : FreeMonoid (FinSyncGen nX nA)) : List Letter :=
  u.toList.map encodeSyncLetter

@[simp] theorem decodeSyncWord_nil : decodeSyncWord nX nA [] = 1 := rfl

@[simp] theorem decodeSyncWord_singleton (l : Letter) :
    decodeSyncWord nX nA [l] = FreeMonoid.of (decodeSyncLetter nX nA l) := rfl

/-- Multiplicativity of word decoding. -/
theorem decodeSyncWord_append (w w' : List Letter) :
    decodeSyncWord nX nA (w ++ w') = decodeSyncWord nX nA w * decodeSyncWord nX nA w' := by
  rw [decodeSyncWord, List.map_append, FreeMonoid.ofList_append]
  rfl

/-- Reversal of a decoded word. -/
theorem decodeSyncWord_reverse (w : List Letter) :
    decodeSyncWord nX nA w.reverse = (decodeSyncWord nX nA w).reverse := by
  rw [decodeSyncWord, List.map_reverse]
  rfl

/-- Only the empty word decodes to the unit. -/
theorem decodeSyncWord_eq_one_iff {w : List Letter} : decodeSyncWord nX nA w = 1 ↔ w = [] := by
  constructor
  · intro h
    have ht := congrArg FreeMonoid.toList h
    rwa [decodeSyncWord, FreeMonoid.toList_ofList, FreeMonoid.toList_one,
      List.map_eq_nil_iff] at ht
  · rintro rfl
    rfl

/-- Decoding inverts canonical word encoding. -/
@[simp] theorem decodeSyncWord_encodeSyncWord (u : FreeMonoid (FinSyncGen nX nA)) :
    decodeSyncWord nX nA (encodeSyncWord u) = u := by
  rw [decodeSyncWord, encodeSyncWord, List.map_map]
  exact congrArg FreeMonoid.ofList (List.map_id'' decodeSyncLetter_encodeSyncLetter u.toList)

/-- Encoding inverts decoding for canonical valid words. -/
theorem encodeSyncWord_decodeSyncWord {w : List Letter}
    (h : ValidWord nX nA w) (ha : IsAliceWord w) :
    encodeSyncWord (decodeSyncWord nX nA w) = w := by
  rw [decodeSyncWord, encodeSyncWord, FreeMonoid.toList_ofList, List.map_map]
  conv_rhs => rw [← List.map_id w]
  exact List.map_congr_left fun l hl => encodeSyncLetter_decodeSyncLetter (h l hl) (ha l hl)

/-- Encoded words are valid. -/
theorem validSyncWord_encode (u : FreeMonoid (FinSyncGen nX nA)) :
    ValidWord nX nA (encodeSyncWord u) := by
  intro l hl
  obtain ⟨g, -, rfl⟩ := List.mem_map.mp hl
  exact validSyncLetter_encode g

/-- Decoding is injective on canonical valid words. -/
theorem decodeSyncWord_injOn {w w' : List Letter} (hw : ValidWord nX nA w)
    (hw' : ValidWord nX nA w') (ha : IsAliceWord w) (ha' : IsAliceWord w')
    (h : decodeSyncWord nX nA w = decodeSyncWord nX nA w') : w = w' := by
  rw [← encodeSyncWord_decodeSyncWord hw ha, h, encodeSyncWord_decodeSyncWord hw' ha']

/-- The canonicaliser really makes all words Alice-tagged. -/
theorem isAliceWord_syncWord (w : List Letter) : IsAliceWord (Coded.syncWord w) := by
  intro l hl
  obtain ⟨l', hl', rfl⟩ := List.mem_map.mp hl
  rcases l' with p | p <;> exact ⟨p, rfl⟩

/-! ## The semantic interpretation and its homomorphism properties -/

/-- The semantic interpretation of a coded polynomial. -/
def interpSync (nX nA : ℕ) (l : CPoly) : NCPoly (FinSyncGen nX nA) :=
  (l.map fun m => single (decodeSyncWord nX nA m.1) (GInt.toC m.2)).sum

@[simp] theorem interpSync_nil : interpSync nX nA [] = 0 := rfl

@[simp] theorem interpSync_cons (m : List Letter × GInt) (l : CPoly) :
    interpSync nX nA (m :: l) =
      single (decodeSyncWord nX nA m.1) (GInt.toC m.2) + interpSync nX nA l := by
  simp [interpSync]

/-- The decoding is additive. -/
theorem interpSync_append (p q : CPoly) :
    interpSync nX nA (p ++ q) = interpSync nX nA p + interpSync nX nA q := by
  simp [interpSync]

theorem decodeSyncWord_syncWord (w : List Letter) :
    decodeSyncWord nX nA (Coded.syncWord w) = decodeSyncWord nX nA w := by
  simp only [decodeSyncWord, Coded.syncWord, List.map_map]
  congr 1
  refine List.map_congr_left fun l _ => ?_
  rcases l with t | t <;> rfl

/-- Canonicalisation of tags preserves the semantic interpretation. -/
theorem interpSync_syncCPoly (p : CPoly) :
    interpSync nX nA (Coded.syncCPoly p) = interpSync nX nA p := by
  induction p with
  | nil => rfl
  | cons m p ih =>
    simp only [Coded.syncCPoly, List.map_cons] at ih ⊢
    rw [interpSync_cons, interpSync_cons, ih, decodeSyncWord_syncWord]

/-- The decoding of a coded negation. -/
theorem interpSync_cneg (p : CPoly) : interpSync nX nA (cneg p) = -interpSync nX nA p := by
  induction p with
  | nil => simp [cneg]
  | cons m p ih =>
    simp only [cneg, List.map_cons] at ih ⊢
    rw [interpSync_cons, ih, interpSync_cons, Coded.toC_gneg, single_neg, neg_add]

/-- The decoding of a coded multiple. -/
theorem interpSync_cscale (c : GInt) (p : CPoly) :
    interpSync nX nA (cscale c p) = GInt.toC c • interpSync nX nA p := by
  induction p with
  | nil => simp [cscale]
  | cons m p ih =>
    simp only [cscale, List.map_cons] at ih ⊢
    rw [interpSync_cons, ih, interpSync_cons, GInt.toC_mul, smul_add, smul_single]

/-- The decoding of a monomial times a coded polynomial. -/
theorem interpSync_map_mul (m : List Letter × GInt) (q : CPoly) :
    interpSync nX nA (q.map fun m' => (m.1 ++ m'.1, GInt.mul m.2 m'.2)) =
      single (decodeSyncWord nX nA m.1) (GInt.toC m.2) * interpSync nX nA q := by
  induction q with
  | nil => simp
  | cons m' q ih =>
    rw [List.map_cons, interpSync_cons, ih, interpSync_cons, mul_add, single_mul_single,
      decodeSyncWord_append, GInt.toC_mul]

/-- The decoding is multiplicative. -/
theorem interpSync_cmul (p q : CPoly) :
    interpSync nX nA (cmul p q) = interpSync nX nA p * interpSync nX nA q := by
  induction p with
  | nil => simp [cmul]
  | cons m p ih =>
    simp only [cmul, List.flatMap_cons] at ih ⊢
    rw [interpSync_append, interpSync_map_mul, ih, interpSync_cons, add_mul]

/-- The decoding commutes with the star. -/
theorem interpSync_cstar (p : CPoly) : interpSync nX nA (cstar p) = star (interpSync nX nA p) := by
  induction p with
  | nil => simp [cstar]
  | cons m p ih =>
    simp only [cstar, List.map_cons] at ih ⊢
    rw [interpSync_cons, ih, interpSync_cons, star_add, star_single, decodeSyncWord_reverse,
      GInt.toC_conj, starRingEnd_apply]

/-- The decoding of a coded constant. -/
theorem interpSync_cconst (c : GInt) : interpSync nX nA (cconst c) = single 1 (GInt.toC c) := by
  simp [cconst]

/-- The decoding of a coded word with coefficient `1`. -/
theorem interpSync_cword (w : List Letter) :
    interpSync nX nA (cword w) = single (decodeSyncWord nX nA w) 1 := by
  simp [cword]

/-- The decoding of the polynomial of an optional letter: `1` or a generator. -/
theorem interpSync_optPoly (g : Option Letter) :
    interpSync nX nA (optPoly g) = (g.map (decodeSyncLetter nX nA)).elim 1 gen := by
  cases g with
  | none => simp [Coded.optPoly, interpSync_cconst, one_def]
  | some l => simp [Coded.optPoly, cletter, interpSync_cword, gen]

/-- The decoding of a concatenation of coded polynomials. -/
theorem interpSync_flatMap {β : Type*} (l : List β) (f : β → CPoly) :
    interpSync nX nA (l.flatMap f) = (l.map fun b => interpSync nX nA (f b)).sum := by
  induction l with
  | nil => simp
  | cons b l ih => rw [List.flatMap_cons, interpSync_append, ih, List.map_cons, List.sum_cons]

/-- The decoding of a list of monomials. -/
theorem interpSync_map {β : Type*} (l : List β) (f : β → List Letter × GInt) :
    interpSync nX nA (l.map f) =
      (l.map fun b => single (decodeSyncWord nX nA (f b).1) (GInt.toC (f b).2)).sum := by
  rw [interpSync, List.map_map]
  rfl

/-! ## Relations and the game polynomial -/

/-- The first player's coded normalisation decodes to `Σ_a syncE x a - 1`. -/
theorem interpSync_aliceNorm (x : ℕ) :
    interpSync nX nA (aliceNorm nA x) =
      ∑ a, syncE (X := Fin (nX + 1)) (A := Fin (nA + 1)) (finOf nX x) a - 1 := by
  rw [aliceNorm, interpSync_append, interpSync_map, sum_map_range, interpSync_cconst,
    Coded.toC_gneg, GInt.toC_ofNat, Nat.cast_one, single_neg, ← one_def, ← sub_eq_add_neg]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  simp [decodeSyncLetter, syncE, gen]

/-- The coded orthogonality relation decodes to the product of two entries. -/
theorem interpSync_syncOrthPoly (t : ℕ × ℕ × ℕ) :
    interpSync nX nA (syncOrthPoly t) =
      syncE (X := Fin (nX + 1)) (A := Fin (nA + 1)) (finOf nX t.1) (finOf nA t.2.1) *
        syncE (X := Fin (nX + 1)) (A := Fin (nA + 1)) (finOf nX t.1) (finOf nA t.2.2) := by
  simp [syncOrthPoly, interpSync, decodeSyncWord, decodeSyncLetter, syncE, gen]

/-- Every valid relation index decodes to a relation. -/
theorem interpSync_syncRelPoly_mem (ρ : SyncRelIdx) (hρ : ValidSyncRel nX nA ρ) :
    interpSync nX nA (syncRelPoly nA ρ) ∈ FinSyncRels nX nA := by
  rcases ρ with x | t
  · exact Or.inl (Or.inl (Or.inl ⟨finOf nX x, (interpSync_aliceNorm x).symm⟩))
  · obtain ⟨hx, ha, hb, hab⟩ := hρ
    have hne : finOf nA t.2.1 ≠ finOf nA t.2.2 := by
      intro h
      apply hab
      have := congrArg Fin.val h
      rw [val_finOf ha, val_finOf hb] at this
      exact this
    exact Or.inr ⟨finOf nX t.1, finOf nA t.2.1, finOf nA t.2.2, hne,
      interpSync_syncOrthPoly t⟩

/-- Every relation is the decoding of a valid relation index. -/
theorem exists_syncRelIdx {ρ : NCPoly (FinSyncGen nX nA)} (hρ : ρ ∈ FinSyncRels nX nA) :
    ∃ i : SyncRelIdx, ValidSyncRel nX nA i ∧ interpSync nX nA (syncRelPoly nA i) = ρ := by
  rcases hρ with ((⟨x, hx⟩ | ⟨y, hy⟩) | ⟨⟨x, y, a, b⟩, hcomm⟩) | ⟨x, a, b, hab, hz⟩
  · refine ⟨Sum.inl (x : ℕ), Nat.lt_succ_iff.mp x.2, ?_⟩
    rw [syncRelPoly, interpSync_aliceNorm, finOf_val]
    exact hx
  · exact y.elim
  · exact y.elim
  · refine ⟨Sum.inr (x.val, a.val, b.val), ⟨Nat.lt_succ_iff.mp x.2, Nat.lt_succ_iff.mp a.2,
      Nat.lt_succ_iff.mp b.2, ?_⟩, ?_⟩
    · intro h
      exact hab (Fin.ext h)
    · rw [syncRelPoly, interpSync_syncOrthPoly]
      simp only [finOf_val]
      exact hz.symm

/-- The coded game polynomial decodes to `W_d` times the synchronous game polynomial. -/
theorem interpSync_Wint (d : GameData) :
    interpSync d.nX d.nA (Wint d) = ((W d : ℕ) : ℂ) • syncGamePoly d.syncGame := by
  have hW : ((W d : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp d.one_le_W)
  rw [Wint, interpSync_flatMap, sum_map_range, syncGamePoly, Finset.smul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [interpSync_flatMap, sum_map_range, Finset.smul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [interpSync_flatMap, sum_map_range, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [interpSync_map, sum_map_range, Finset.smul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [show d.syncGame.μ x y = d.game.μ x y from rfl,
    show d.syncGame.D x y a b = d.game.D x y a b from rfl,
    HaltingGameValue.GameData.game_μ_eq, HaltingGameValue.GameData.game_D_eq, smul_smul]
  have hword : decodeSyncWord d.nX d.nA
      [Sum.inl ((x : ℕ), (a : ℕ)), Sum.inr ((y : ℕ), (b : ℕ))] =
      FreeMonoid.of (Sum.inl (x, a)) * FreeMonoid.of (Sum.inl (y, b)) := by
    simp [decodeSyncWord, decodeSyncLetter]
  rw [hword, syncE, syncE, gen, gen, single_mul_single, smul_single, mul_one, GInt.toC_ofNat]
  congr 1
  split_ifs
  · push_cast
    field_simp
  · simp

/-! ## Coefficients and dominance -/

/-- The support of the decoding lies in the decoded words. -/
theorem support_interpSync_subset [DecidableEq (FreeMonoid (FinSyncGen nX nA))] (l : CPoly) :
    (interpSync nX nA l).coeff.support ⊆
      (l.map Prod.fst).toFinset.image (decodeSyncWord nX nA) := by
  induction l with
  | nil => simp
  | cons m l ih =>
    rw [interpSync_cons, coeff_add, coeff_single]
    refine Finsupp.support_add.trans (Finset.union_subset ?_ (ih.trans ?_))
    · refine Finsupp.support_single_subset.trans ?_
      simp
    · apply Finset.image_subset_image
      simp [List.toFinset_cons, Finset.subset_insert]

/-- The merged coefficient of a valid canonical word in a valid canonical coded polynomial is the
coefficient of its decoding. -/
theorem coeff_interpSync {l : CPoly} (hl : ValidCPoly nX nA l)
    (hla : ∀ m ∈ l, IsAliceWord m.1) {w : List Letter}
    (hw : ValidWord nX nA w) (ha : IsAliceWord w) :
    (interpSync nX nA l).coeff (decodeSyncWord nX nA w) = GInt.toC (coeffRaw l w) := by
  classical
  induction l with
  | nil => simp [Coded.coeffRaw_nil]
  | cons m l ih =>
    rw [interpSync_cons, coeff_add, Finsupp.add_apply,
      ih (fun m' hm' => hl m' (List.mem_cons_of_mem _ hm'))
        (fun m' hm' => hla m' (List.mem_cons_of_mem _ hm')),
      Coded.coeffRaw_cons, coeff_single_apply]
    by_cases h : m.1 = w
    · rw [ite_eq_left (congrArg _ h), ite_eq_left h, GInt.toC_add]
    · have h' : decodeSyncWord nX nA m.1 ≠ decodeSyncWord nX nA w := fun h' =>
        h (decodeSyncWord_injOn (hl m List.mem_cons_self) hw (hla m List.mem_cons_self) ha h')
      rw [ite_eq_right h', ite_eq_right h, zero_add]

/-- **The coded dominance test is dominance of the decoding**, for valid canonical coded
polynomials. -/
theorem isDominant_iff_dominant_interpSync {l : CPoly} (hl : ValidCPoly nX nA l)
    (hla : ∀ m ∈ l, IsAliceWord m.1) :
    Coded.IsDominant l ↔ Dominant (interpSync nX nA l) := by
  classical
  set S := (l.map Prod.fst).toFinset with hSdef
  have hS : ∀ m ∈ l, m.1 ∈ S := fun m hm => List.mem_toFinset.mpr (List.mem_map_of_mem hm)
  have hvS : ∀ w ∈ S, ValidWord nX nA w := by
    intro w hw
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hw)
    exact hl m hm
  have haS : ∀ w ∈ S, IsAliceWord w := by
    intro w hw
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hw)
    exact hla m hm
  have himg : (S.image (decodeSyncWord nX nA)).erase 1 =
      (S.erase []).image (decodeSyncWord nX nA) := by
    ext u
    simp only [Finset.mem_erase, Finset.mem_image]
    constructor
    · rintro ⟨hu, w, hw, rfl⟩
      exact ⟨w, ⟨fun h => hu (decodeSyncWord_eq_one_iff.mpr h), hw⟩, rfl⟩
    · rintro ⟨w, ⟨hne, hw⟩, rfl⟩
      exact ⟨fun h => hne (decodeSyncWord_eq_one_iff.mp h), w, hw, rfl⟩
  have hinj : Set.InjOn (decodeSyncWord nX nA) (S.erase [] : Set (List Letter)) :=
    fun w hw w' hw' h => decodeSyncWord_injOn (hvS w (Finset.mem_of_mem_erase hw))
      (hvS w' (Finset.mem_of_mem_erase hw')) (haS w (Finset.mem_of_mem_erase hw))
      (haS w' (Finset.mem_of_mem_erase hw')) h
  rw [Coded.isDominant_iff_sum l hS, dominant_iff_of_subset _ (support_interpSync_subset l), himg,
    Finset.sum_image hinj, ← decodeSyncWord_nil,
    coeff_interpSync hl hla (fun _ h => absurd h List.not_mem_nil)
      (fun _ h => absurd h List.not_mem_nil)]
  refine Iff.of_eq (congrArg₂ _ (Finset.sum_congr rfl fun w hw => ?_) rfl)
  rw [coeff_interpSync hl hla (hvS w (Finset.mem_of_mem_erase hw))
    (haS w (Finset.mem_of_mem_erase hw))]

/-- The canonicalised residual is Alice-tagged. -/
theorem isAliceWord_trCertRh (d : GameData) (p q : ℕ) (cert : TrCert) :
    ∀ m ∈ trCertRh d p q cert, IsAliceWord m.1 := by
  intro m hm
  simp only [trCertRh, Coded.syncCPoly] at hm
  obtain ⟨m', -, rfl⟩ := List.mem_map.mp hm
  exact isAliceWord_syncWord m'.1

/-! ## Decoded certificates -/

/-- The decoded hermitian squares of a synchronous certificate. -/
def decodeSyncSos (nX nA : ℕ) (sos : List (Option Letter × CPoly)) :
    List (Option (FinSyncGen nX nA) × NCPoly (FinSyncGen nX nA)) :=
  sos.map fun t => (t.1.map (decodeSyncLetter nX nA), interpSync nX nA t.2)

/-- A default relation, used only in the semantically unreachable branch of the ideal decoder. -/
def defaultSyncRel (nX nA : ℕ) :
    {ρ : NCPoly (FinSyncGen nX nA) // ρ ∈ FinSyncRels nX nA} :=
  ⟨interpSync nX nA (syncRelPoly nA (Sum.inl 0)),
    interpSync_syncRelPoly_mem (Sum.inl 0) (Nat.zero_le nX)⟩

/-- The decoding of one ordinary ideal monomial. -/
def decodeSyncIdealEntry (nX nA : ℕ) (t : GInt × List Letter × SyncRelIdx × List Letter) :
    ℂ × FreeMonoid (FinSyncGen nX nA) × {ρ : NCPoly (FinSyncGen nX nA) // ρ ∈ FinSyncRels nX nA} ×
      FreeMonoid (FinSyncGen nX nA) :=
  (GInt.toC t.1, decodeSyncWord nX nA t.2.1,
    if h : ValidSyncRel nX nA t.2.2.1 then
      ⟨interpSync nX nA (syncRelPoly nA t.2.2.1), interpSync_syncRelPoly_mem t.2.2.1 h⟩
    else defaultSyncRel nX nA,
    decodeSyncWord nX nA t.2.2.2)

/-- The decoded ideal monomials of a synchronous certificate. -/
def decodeSyncIdeal (nX nA : ℕ) (ideal : SyncIdeal) :
    List (ℂ × FreeMonoid (FinSyncGen nX nA) ×
      {ρ : NCPoly (FinSyncGen nX nA) // ρ ∈ FinSyncRels nX nA} ×
      FreeMonoid (FinSyncGen nX nA)) :=
  ideal.map (decodeSyncIdealEntry nX nA)

/-- The decoded scalar-linear commutator terms of a synchronous certificate. -/
def decodeSyncComm (nX nA : ℕ) (comm : SyncComm) :
    List (ℂ × FreeMonoid (FinSyncGen nX nA) × FreeMonoid (FinSyncGen nX nA)) :=
  comm.map fun t => (GInt.toC t.1, decodeSyncWord nX nA t.2.1, decodeSyncWord nX nA t.2.2)

/-- The decoding of the coded hermitian squares of a certificate. -/
theorem interpSync_sosSum (sos : List (Option Letter × CPoly)) :
    interpSync nX nA (sosSum sos) = sosPoly (decodeSyncSos nX nA sos) := by
  induction sos with
  | nil => simp [sosSum, decodeSyncSos]
  | cons t sos ih =>
    simp only [sosSum, decodeSyncSos, List.flatMap_cons, List.map_cons] at ih ⊢
    rw [interpSync_append, ih, sosPoly_cons, interpSync_cmul, interpSync_cmul, interpSync_cstar,
      interpSync_optPoly]

/-- The decoding of one ordinary ideal summand. -/
theorem interpSync_syncIdealSummand (t : GInt × List Letter × SyncRelIdx × List Letter)
    (h : ValidSyncRel nX nA t.2.2.1) :
    interpSync nX nA
        (cscale t.1 (cmul (cmul (cword t.2.1) (syncRelPoly nA t.2.2.1)) (cword t.2.2.2))) =
      (decodeSyncIdealEntry nX nA t).1 •
        (single (decodeSyncIdealEntry nX nA t).2.1 1 *
          (decodeSyncIdealEntry nX nA t).2.2.1.1 *
          single (decodeSyncIdealEntry nX nA t).2.2.2 1) := by
  simp only [decodeSyncIdealEntry, dite_eq_left h, interpSync_cscale, interpSync_cmul,
    interpSync_cword]

/-- The decoding of the coded ideal monomials of a certificate. -/
theorem interpSync_syncIdealSum (ideal : SyncIdeal)
    (h : ∀ t ∈ ideal, ValidSyncRel nX nA t.2.2.1) :
    interpSync nX nA (syncIdealSum nA ideal) = idealPoly (decodeSyncIdeal nX nA ideal) := by
  induction ideal with
  | nil => simp [syncIdealSum, decodeSyncIdeal]
  | cons t ideal ih =>
    have ht : t ∈ t :: ideal := List.mem_cons_self ..
    have htail : ∀ u ∈ ideal, ValidSyncRel nX nA u.2.2.1 :=
      fun u hu => h u (List.mem_cons_of_mem _ hu)
    rw [syncIdealSum, List.flatMap_cons, interpSync_append,
      show ideal.flatMap (fun t => cscale t.1
          (cmul (cmul (cword t.2.1) (syncRelPoly nA t.2.2.1)) (cword t.2.2.2))) =
        syncIdealSum nA ideal from rfl,
      ih htail]
    change interpSync nX nA
        (cscale t.1 (cmul (cmul (cword t.2.1) (syncRelPoly nA t.2.2.1)) (cword t.2.2.2))) +
        idealPoly (decodeSyncIdeal nX nA ideal) =
      idealPoly (decodeSyncIdealEntry nX nA t :: decodeSyncIdeal nX nA ideal)
    rw [idealPoly_cons, interpSync_syncIdealSummand t (h t ht)]

/-- The decoding of one scalar-linear commutator summand. -/
theorem interpSync_commutator (t : GInt × List Letter × List Letter) :
    interpSync nX nA (cscale t.1 (commutatorCPoly (cword t.2.1, cword t.2.2))) =
      GInt.toC t.1 •
        (single (decodeSyncWord nX nA t.2.1) 1 * single (decodeSyncWord nX nA t.2.2) 1 -
          single (decodeSyncWord nX nA t.2.2) 1 * single (decodeSyncWord nX nA t.2.1) 1) := by
  simp only [interpSync_cscale, commutatorCPoly, cadd, interpSync_append, interpSync_cneg,
    interpSync_cmul, interpSync_cword, sub_eq_add_neg]

/-- The decoding of the scalar-linear commutator sum. -/
theorem interpSync_syncCommSum (comm : SyncComm) :
    interpSync nX nA (syncCommSum comm) = wordCommutatorPoly (decodeSyncComm nX nA comm) := by
  induction comm with
  | nil => simp [syncCommSum, decodeSyncComm]
  | cons t comm ih =>
    simp only [syncCommSum, decodeSyncComm, List.flatMap_cons, List.map_cons] at ih ⊢
    rw [interpSync_append, ih, wordCommutatorPoly_cons, interpSync_commutator]

/-- The decoded residual of a certificate. -/
theorem interpSync_trCertR (d : GameData) (p q : ℕ) (cert : TrCert)
    (h : ValidTrCert d.nX d.nA cert) :
    interpSync d.nX d.nA (trCertR d p q cert) =
      ((cert.1 * cert.1 * p * W d : ℕ) : ℂ) • (1 : NCPoly (FinSyncGen d.nX d.nA)) -
        ((cert.1 * cert.1 * q : ℕ) : ℂ) •
          (((W d : ℕ) : ℂ) • syncGamePoly d.syncGame) -
        sosPoly (decodeSyncSos d.nX d.nA cert.2.1) -
        idealPoly (decodeSyncIdeal d.nX d.nA cert.2.2.1) -
        wordCommutatorPoly (decodeSyncComm d.nX d.nA cert.2.2.2) := by
  rw [trCertR, interpSync_append, interpSync_append, interpSync_append, interpSync_append,
    interpSync_cneg, interpSync_cneg, interpSync_cneg, interpSync_cneg,
    interpSync_cscale, interpSync_cscale, interpSync_cconst, interpSync_Wint,
    interpSync_sosSum, interpSync_syncIdealSum _ (fun t ht => (h.2.1 t ht).2.1),
    interpSync_syncCommSum,
    GInt.toC_ofNat, GInt.toC_ofNat, GInt.toC_ofNat, Nat.cast_one, ← one_def]
  abel

/-- The decoded hermitian residual of a certificate. -/
theorem interpSync_trCertRh (d : GameData) (p q : ℕ) (cert : TrCert) :
    interpSync d.nX d.nA (trCertRh d p q cert) =
      interpSync d.nX d.nA (trCertR d p q cert) +
        star (interpSync d.nX d.nA (trCertR d p q cert)) := by
  rw [trCertRh, interpSync_syncCPoly, interpSync_append, interpSync_cstar]

/-- The decoded residual is the tracial residual, at `κ = q·W_d` and `r = p/q`. -/
theorem interpSync_trCertR_eq (d : GameData) (p : ℕ) {q : ℕ} (hq : q ≠ 0) (cert : TrCert)
    (h : ValidTrCert d.nX d.nA cert) :
    interpSync d.nX d.nA (trCertR d p q cert) =
      tracialResidual d.syncGame ((q : ℝ) * W d) ((p : ℝ) / q) cert.1
        (decodeSyncSos d.nX d.nA cert.2.1)
        (decodeSyncIdeal d.nX d.nA cert.2.2.1)
        (decodeSyncComm d.nX d.nA cert.2.2.2) := by
  have hq' : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq
  have hreal : ∀ (c : ℝ) (x : NCPoly (FinSyncGen d.nX d.nA)), c • x = (c : ℂ) • x :=
    fun _ _ => rfl
  have hmain :
      ((cert.1 * cert.1 * p * W d : ℕ) : ℂ) • (1 : NCPoly (FinSyncGen d.nX d.nA)) -
        ((cert.1 * cert.1 * q : ℕ) : ℂ) •
          (((W d : ℕ) : ℂ) • syncGamePoly d.syncGame) =
      ((cert.1 : ℂ) ^ 2) •
        ((((q : ℝ) * W d) * ((p : ℝ) / q)) • (1 : NCPoly (FinSyncGen d.nX d.nA)) -
          ((q : ℝ) * W d) • syncGamePoly d.syncGame) := by
    rw [hreal, hreal, smul_sub, smul_smul, smul_smul, smul_smul]
    have h1 : ((cert.1 * cert.1 * p * W d : ℕ) : ℂ) =
        (cert.1 : ℂ) ^ 2 * (((q : ℝ) * W d) * ((p : ℝ) / q) : ℂ) := by
      push_cast
      field_simp
    have h2 : ((cert.1 * cert.1 * q : ℕ) : ℂ) * ((W d : ℕ) : ℂ) =
        (cert.1 : ℂ) ^ 2 * (((q : ℝ) * W d : ℝ) : ℂ) := by
      push_cast
      ring
    rw [h1, h2]
    push_cast
    rfl
  rw [interpSync_trCertR d p q cert h, tracialResidual, hmain]

/-! ## Encoding certificates -/

/-- The code of a synchronous polynomial: its monomials, in the order of `Finset.toList`. -/
def encodeSyncPoly (nX nA : ℕ) (s : NCPoly (FinSyncGen nX nA)) : CPoly :=
  s.coeff.support.toList.map fun w => (encodeSyncWord w, encodeC (s.coeff w))

/-- The code of a synchronous polynomial with Gaussian-integer coefficients is exact. -/
theorem interpSync_encodeSyncPoly {s : NCPoly (FinSyncGen nX nA)}
    (hs : ∀ w, ∃ m n : ℤ, s.coeff w = m + n * Complex.I) :
    interpSync nX nA (encodeSyncPoly nX nA s) = s := by
  rw [encodeSyncPoly, interpSync_map, Finset.sum_map_toList]
  conv_rhs => rw [← sum_support_single s]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [decodeSyncWord_encodeSyncWord, toC_encodeC (hs w)]

/-- The code of a synchronous polynomial is valid. -/
theorem validSyncCPoly_encodeSyncPoly (s : NCPoly (FinSyncGen nX nA)) :
    ValidCPoly nX nA (encodeSyncPoly nX nA s) := by
  intro m hm
  obtain ⟨w, -, rfl⟩ := List.mem_map.mp hm
  exact validSyncWord_encode w

/-- The code of a list of hermitian squares. -/
def encodeSyncSos (nX nA : ℕ)
    (σ : List (Option (FinSyncGen nX nA) × NCPoly (FinSyncGen nX nA))) :
    List (Option Letter × CPoly) :=
  σ.map fun t => (t.1.map encodeSyncLetter, encodeSyncPoly nX nA t.2)

/-- The code of hermitian squares with Gaussian-integer coefficients is exact. -/
theorem decodeSyncSos_encodeSyncSos {σ : List (Option (FinSyncGen nX nA) ×
    NCPoly (FinSyncGen nX nA))}
    (hσ : ∀ t ∈ σ, ∀ w, ∃ m n : ℤ, t.2.coeff w = m + n * Complex.I) :
    decodeSyncSos nX nA (encodeSyncSos nX nA σ) = σ := by
  rw [decodeSyncSos, encodeSyncSos, List.map_map]
  conv_rhs => rw [← List.map_id σ]
  refine List.map_congr_left fun t ht => ?_
  simp [Option.map_map, Function.comp_def, interpSync_encodeSyncPoly (hσ t ht)]

/-- The code of a relation: a valid relation index decoding to it. -/
def syncRelIdxOf (nX nA : ℕ)
    (ρ : {ρ : NCPoly (FinSyncGen nX nA) // ρ ∈ FinSyncRels nX nA}) : SyncRelIdx :=
  Classical.choose (exists_syncRelIdx ρ.2)

/-- The code of a relation index is valid. -/
theorem validSyncRel_syncRelIdxOf (ρ :
    {ρ : NCPoly (FinSyncGen nX nA) // ρ ∈ FinSyncRels nX nA}) :
    ValidSyncRel nX nA (syncRelIdxOf nX nA ρ) :=
  (Classical.choose_spec (exists_syncRelIdx ρ.2)).1

/-- The code of a relation index decodes to it. -/
theorem interpSync_syncRelPoly_syncRelIdxOf (ρ :
    {ρ : NCPoly (FinSyncGen nX nA) // ρ ∈ FinSyncRels nX nA}) :
    interpSync nX nA (syncRelPoly nA (syncRelIdxOf nX nA ρ)) = ρ.1 :=
  (Classical.choose_spec (exists_syncRelIdx ρ.2)).2

/-- The code of one ordinary ideal monomial. -/
def encodeSyncIdealEntry (nX nA : ℕ)
    (t : ℂ × FreeMonoid (FinSyncGen nX nA) ×
      {ρ : NCPoly (FinSyncGen nX nA) // ρ ∈ FinSyncRels nX nA} ×
      FreeMonoid (FinSyncGen nX nA)) :
    GInt × List Letter × SyncRelIdx × List Letter :=
  (encodeC t.1, encodeSyncWord t.2.1, syncRelIdxOf nX nA t.2.2.1, encodeSyncWord t.2.2.2)

/-- The code of a list of ordinary ideal monomials. -/
def encodeSyncIdeal (nX nA : ℕ)
    (ι : List (ℂ × FreeMonoid (FinSyncGen nX nA) ×
      {ρ : NCPoly (FinSyncGen nX nA) // ρ ∈ FinSyncRels nX nA} ×
      FreeMonoid (FinSyncGen nX nA))) : SyncIdeal :=
  ι.map (encodeSyncIdealEntry nX nA)

/-- The code of a list of scalar-linear commutator terms. -/
def encodeSyncComm (nX nA : ℕ)
    (γ : List (ℂ × FreeMonoid (FinSyncGen nX nA) × FreeMonoid (FinSyncGen nX nA))) :
    SyncComm :=
  γ.map fun t => (encodeC t.1, encodeSyncWord t.2.1, encodeSyncWord t.2.2)

/-- The code of ideal monomials with Gaussian-integer coefficients is exact. -/
theorem decodeSyncIdeal_encodeSyncIdeal {ι : List (ℂ × FreeMonoid (FinSyncGen nX nA) ×
    {ρ : NCPoly (FinSyncGen nX nA) // ρ ∈ FinSyncRels nX nA} ×
    FreeMonoid (FinSyncGen nX nA))}
    (hι : ∀ t ∈ ι, ∃ m n : ℤ, t.1 = m + n * Complex.I) :
    decodeSyncIdeal nX nA (encodeSyncIdeal nX nA ι) = ι := by
  rw [decodeSyncIdeal, encodeSyncIdeal, List.map_map]
  conv_rhs => rw [← List.map_id ι]
  refine List.map_congr_left fun t ht => ?_
  obtain ⟨a, b, c, d⟩ := t
  simp only [Function.comp_apply, encodeSyncIdealEntry, decodeSyncIdealEntry]
  rw [toC_encodeC (hι (a, b, c, d) ht), decodeSyncWord_encodeSyncWord,
    decodeSyncWord_encodeSyncWord]
  have hv := validSyncRel_syncRelIdxOf (nX := nX) (nA := nA) c
  simp only [hv, ↓reduceDIte]
  exact congrArg (fun x => (a, b, x, d))
    (Subtype.ext (interpSync_syncRelPoly_syncRelIdxOf c))

/-- The code of scalar-linear commutator terms with Gaussian-integer coefficients is exact. -/
theorem decodeSyncComm_encodeSyncComm {γ : List (ℂ × FreeMonoid (FinSyncGen nX nA) ×
    FreeMonoid (FinSyncGen nX nA))}
    (hγ : ∀ t ∈ γ, ∃ m n : ℤ, t.1 = m + n * Complex.I) :
    decodeSyncComm nX nA (encodeSyncComm nX nA γ) = γ := by
  rw [decodeSyncComm, encodeSyncComm, List.map_map]
  conv_rhs => rw [← List.map_id γ]
  refine List.map_congr_left fun t ht => ?_
  obtain ⟨a, b, c⟩ := t
  simp only [Function.comp_apply]
  rw [toC_encodeC (hγ (a, b, c) ht), decodeSyncWord_encodeSyncWord, decodeSyncWord_encodeSyncWord]
  rfl

/-- The code of a certificate is valid. -/
theorem validTrCert_encode (N : ℕ)
    (σ : List (Option (FinSyncGen nX nA) × NCPoly (FinSyncGen nX nA)))
    (ι : List (ℂ × FreeMonoid (FinSyncGen nX nA) ×
      {ρ : NCPoly (FinSyncGen nX nA) // ρ ∈ FinSyncRels nX nA} ×
      FreeMonoid (FinSyncGen nX nA)))
    (γ : List (ℂ × FreeMonoid (FinSyncGen nX nA) × FreeMonoid (FinSyncGen nX nA))) :
    ValidTrCert nX nA (N, encodeSyncSos nX nA σ, encodeSyncIdeal nX nA ι,
      encodeSyncComm nX nA γ) := by
  refine ⟨fun t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · obtain ⟨u, -, rfl⟩ := List.mem_map.mp ht
    refine ⟨?_, validSyncCPoly_encodeSyncPoly _⟩
    cases u.1 with
    | none => trivial
    | some g => exact validSyncLetter_encode g
  · obtain ⟨u, -, rfl⟩ := List.mem_map.mp ht
    exact ⟨validSyncWord_encode _, validSyncRel_syncRelIdxOf _, validSyncWord_encode _⟩
  · obtain ⟨u, -, rfl⟩ := List.mem_map.mp ht
    exact ⟨validSyncWord_encode _, validSyncWord_encode _⟩

/-! ## The tracial cone value and the commuting value -/

/-- **The tracial cone value is the commuting value of the synchronous game.** The two
inequalities are the C\*-pullback (`commValue_le_tracialConeValue`) and the GNS pointwise bound
(`re_syncGamePoly_le_commValue`). -/
theorem tracialConeValue_eq_commValue {X A : Type} [Fintype X] [Fintype A] [DecidableEq A]
    (G : SynchronousGame X A) : tracialConeValue G = commValue G := by
  refine le_antisymm ?_ (commValue_le_tracialConeValue G)
  exact Real.iSup_le (fun L => re_syncGamePoly_le_commValue L.2 G) (commValue_nonneg G)

/-! ## Soundness and completeness -/

/-- **Soundness of the coded check**: an accepted synchronous tracial certificate for `(d, p, q)`
bounds the commuting value of `d.syncGame` strictly below `p / q`. -/
theorem checkTracialUpper_sound {d : GameData} {p q : ℕ} {cert : TrCert}
    (h : CheckTracialUpper (d, p, q) cert) :
    commValue d.syncGame < (p : ℝ) / q := by
  obtain ⟨hq, hN, hvalid, hdom⟩ := h
  have : Nonempty (Fin (d.nA + 1)) := ⟨0⟩
  have : Nonempty {L : NCPoly (FinSyncGen d.nX d.nA) →ₗ[ℂ] ℂ // IsTracialConeState L} :=
    nonempty_tracialConeState d.syncGame
  have hκ : (0 : ℝ) < q * W d :=
    mul_pos (Nat.cast_pos.mpr hq) (cast_W_pos d)
  rw [isDominant_iff_dominant_interpSync (Coded.validSyncCPoly_trCertRh hvalid p q)
    (isAliceWord_trCertRh d p q cert)] at hdom
  rw [interpSync_trCertRh, interpSync_trCertR_eq d p hq.ne' cert hvalid] at hdom
  have hlt := tracialConeValue_lt_of_certificate (G := d.syncGame) (κ := (q : ℝ) * W d)
    (r := (p : ℝ) / q) (N := cert.1) hκ hN
    (decodeSyncSos d.nX d.nA cert.2.1) (decodeSyncIdeal d.nX d.nA cert.2.2.1)
    (decodeSyncComm d.nX d.nA cert.2.2.2) hdom
  rw [tracialConeValue_eq_commValue d.syncGame] at hlt
  exact hlt

/-- **Completeness of the coded check**: if the commuting value of `d.syncGame` is strictly below
`p / q`, some synchronous tracial certificate for `(d, p, q)` is accepted. -/
theorem checkTracialUpper_complete {d : GameData} {p q : ℕ}
    (h : commValue d.syncGame < (p : ℝ) / q) :
    ∃ cert, CheckTracialUpper (d, p, q) cert := by
  have hq : q ≠ 0 := by
    rintro rfl
    rw [Nat.cast_zero, div_zero] at h
    exact absurd h (not_lt.mpr (commValue_nonneg d.syncGame))
  have : Nonempty (Fin (d.nA + 1)) := ⟨0⟩
  have hcone : tracialConeValue d.syncGame < (p : ℝ) / q := by
    rwa [tracialConeValue_eq_commValue d.syncGame]
  have hκ : (0 : ℝ) < q * W d :=
    mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hq)) (cast_W_pos d)
  obtain ⟨N, hN, σ, ι, γ, hσ, hι, hγ, hdom⟩ :=
    exists_tracialCertificate_of_lt (G := d.syncGame) (κ := (q : ℝ) * W d)
      (r := (p : ℝ) / q) hκ hcone
  refine ⟨(N, encodeSyncSos d.nX d.nA σ, encodeSyncIdeal d.nX d.nA ι,
    encodeSyncComm d.nX d.nA γ), ?_⟩
  have hv : ValidTrCert d.nX d.nA
      (N, encodeSyncSos d.nX d.nA σ, encodeSyncIdeal d.nX d.nA ι,
        encodeSyncComm d.nX d.nA γ) :=
    validTrCert_encode (nX := d.nX) (nA := d.nA) N σ ι γ
  refine ⟨Nat.pos_of_ne_zero hq, hN, hv, ?_⟩
  rw [isDominant_iff_dominant_interpSync (Coded.validSyncCPoly_trCertRh hv p q)
      (isAliceWord_trCertRh d p q
        (N, encodeSyncSos d.nX d.nA σ, encodeSyncIdeal d.nX d.nA ι,
          encodeSyncComm d.nX d.nA γ)),
    interpSync_trCertRh,
    interpSync_trCertR_eq d p hq
      (N, encodeSyncSos d.nX d.nA σ, encodeSyncIdeal d.nX d.nA ι,
        encodeSyncComm d.nX d.nA γ) hv,
    decodeSyncSos_encodeSyncSos hσ, decodeSyncIdeal_encodeSyncIdeal hι,
    decodeSyncComm_encodeSyncComm hγ]
  exact hdom

/-- **The synchronous tracial upper-bound check characterises the thresholds above the commuting
value of the synchronous game.** -/
theorem checkTracialUpper_iff (x : GameData × ℕ × ℕ) :
    (∃ cert, CheckTracialUpper x cert) ↔ commValue x.1.syncGame < (x.2.1 : ℝ) / x.2.2 :=
  ⟨fun ⟨_, h⟩ => checkTracialUpper_sound h, fun h => checkTracialUpper_complete h⟩

end Tsirelson

/-! ## Upper semidecidability of the synchronous tracial value -/

open HaltingGameValue (GameData)

/-- The set of thresholds above the synchronous tracial (equivalently, commuting) value is
recursively enumerable. -/
abbrev TracialUpperRE : Prop :=
  REPred (fun x : GameData × ℕ × ℕ =>
    commValue x.1.syncGame < (x.2.1 : ℝ) / x.2.2)

/-- **The synchronous tracial value is recursively enumerable from above.** The semidecider
searches for a certificate accepted by the primitive recursive check
`Tsirelson.Coded.CheckTracialUpper`. -/
theorem tracialUpperRE : TracialUpperRE :=
  (ValueApprox.REPred.of_primrecRel_exists Tsirelson.Coded.primrecRel_checkTracialUpper).of_eq
    Tsirelson.checkTracialUpper_iff

end NonmatricialTrace.Tracial

end
