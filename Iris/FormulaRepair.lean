module

public import Iris.Complexity

@[expose] public section

namespace Iris.FormulaRepair

open Iris.Complexity Iris.PolyTime

/-! ### Well-formed formula encodings

The image of `formulaBits` is recognized by a finite automaton. A two-stack machine runs the
automaton while copying its input to the auxiliary stack. It returns the input when the automaton
accepts and the encoding `[false]` of the unsatisfiable formula `[[]]` otherwise. Composed with a
reduction to `SatLang`, this gives a reduction whose output encodes a CNF formula on every input. -/

/-- States of the automaton for the image of `formulaBits`. -/
inductive St
  | A | B | N0 | D | Nb | SG | Dead
  deriving DecidableEq

instance : Fintype St :=
  Fintype.ofList [St.A, St.B, St.N0, St.D, St.Nb, St.SG, St.Dead] (fun x => by cases x <;> simp)

/-- Transition function: `A` is between clauses, `B` is inside a clause after a literal, `N0`
and `Nb` read a variable number (after a digit `1`, resp. `0`), `D` expects a digit, `SG` expects
a sign. -/
def dfaStep : St → Bool → St
  | .A, true => .N0
  | .A, false => .A
  | .B, true => .N0
  | .B, false => .A
  | .N0, true => .D
  | .N0, false => .SG
  | .D, true => .N0
  | .D, false => .Nb
  | .Nb, true => .D
  | .Nb, false => .Dead
  | .SG, _ => .B
  | .Dead, _ => .Dead

/-- Run of the automaton. -/
def dfaRun : St → List Bool → St
  | q, [] => q
  | q, b :: s => dfaRun (dfaStep q b) s

theorem run_cons (q : St) (b : Bool) (s : List Bool) :
    dfaRun q (b :: s) = dfaRun (dfaStep q b) s := rfl

theorem dfaStep_SG (b : Bool) : dfaStep St.SG b = St.B := by
  cases b <;> rfl

theorem repairIte_pos {α : Type*} {p : Prop} [Decidable p] (h : p) {a b : α} :
    (if p then a else b) = a := by
  simp [h]

theorem repairIte_neg {α : Type*} {p : Prop} [Decidable p] (h : ¬p) {a b : α} :
    (if p then a else b) = b := by
  simp [h]

/-- The output of the repair step. -/
def repair (s : List Bool) : List Bool :=
  if dfaRun St.A s = St.A then s else [false]

/-! #### Encodings of digit lists -/

/-- The binary digits of a number, each written as `true, d`. -/
def digitPairs (ds : List ℕ) : List Bool := ds.flatMap (fun d => [true, decide (d = 1)])

theorem digitPairs_nil : digitPairs [] = [] := rfl

theorem digitPairs_cons (d : ℕ) (ds : List ℕ) :
    digitPairs (d :: ds) = true :: decide (d = 1) :: digitPairs ds := by
  simp [digitPairs]

/-- `lastOk b ds`: the last digit of `ds` is `1`, or `ds = []` and `b = true`. -/
def lastOk : Bool → List ℕ → Bool
  | b, [] => b
  | _, d :: r => lastOk (decide (d = 1)) r

theorem lastOk_digits (n : ℕ) :
    ∀ b : Bool, (n ≠ 0 ∨ b = true) → lastOk b (Nat.digits 2 n) = true := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro b hb
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h
      rcases hb with hb | hb
      · exact absurd rfl hb
      · rw [Nat.digits_zero]
        exact hb
    · rw [Nat.digits_def' (by norm_num : 1 < 2) h]
      show lastOk (decide (n % 2 = 1)) (Nat.digits 2 (n / 2)) = true
      apply ih (n / 2) (by omega)
      by_cases h2 : n / 2 = 0
      · right
        simp only [decide_eq_true_eq]
        omega
      · left
        exact h2

theorem lastOk_getLast (ds : List ℕ) :
    ∀ (b : Bool) (hne : ds ≠ []), lastOk b ds = true → ds.getLast hne = 1 := by
  induction ds with
  | nil => intro b hne; exact absurd rfl hne
  | cons d r ih =>
    intro b _ h
    cases r with
    | nil => exact of_decide_eq_true h
    | cons e r' =>
      rw [List.getLast_cons_cons]
      exact ih (decide (d = 1)) (List.cons_ne_nil e r') h

theorem digits_of_lastOk {ds : List ℕ} (hds : ∀ d ∈ ds, d < 2) (h : lastOk true ds = true) :
    Nat.digits 2 (Nat.ofDigits 2 ds) = ds :=
  Nat.digits_ofDigits 2 (by norm_num) ds hds
    (fun hne => by rw [lastOk_getLast ds true hne h]; norm_num)

/-! #### Splitting the encodings -/

theorem natBits_append (n : ℕ) (t : List Bool) :
    natBits n ++ t = digitPairs (Nat.digits 2 n) ++ false :: t := by
  simp [natBits, digitPairs]

theorem litBits_append (l : ℕ × Bool) (t : List Bool) :
    litBits l ++ t = true :: (natBits l.1 ++ l.2 :: t) := by
  simp [litBits]

theorem clauseBits_append (c : List (ℕ × Bool)) (t : List Bool) :
    clauseBits c ++ t = c.flatMap litBits ++ false :: t := by
  simp [clauseBits]

theorem formulaBits_nil : formulaBits [] = [] := rfl

theorem formulaBits_cons (c : List (ℕ × Bool)) (φ : List (List (ℕ × Bool))) :
    formulaBits (c :: φ) = clauseBits c ++ formulaBits φ := by
  simp [formulaBits]

theorem lit_of_nat {ds : List ℕ} (hds : ∀ d ∈ ds, d < 2) (hlast : lastOk true ds = true)
    (sb : Bool) (rest : List Bool) :
    true :: (digitPairs ds ++ false :: sb :: rest) = litBits (Nat.ofDigits 2 ds, sb) ++ rest := by
  simp only [litBits_append]
  rw [natBits_append, digits_of_lastOk hds hlast]

/-! #### Every encoded formula is accepted -/

theorem run_pairs (ds : List ℕ) :
    ∀ (q : St) (t : List Bool), (q = St.N0 ∨ q = St.Nb) →
      lastOk (decide (q = St.N0)) ds = true → dfaRun q (digitPairs ds ++ t) = dfaRun St.N0 t := by
  induction ds with
  | nil =>
    intro q t _ h
    have hq0 : q = St.N0 := of_decide_eq_true h
    subst hq0
    rfl
  | cons d ds ih =>
    intro q t hq h
    have h' : lastOk (decide (d = 1)) ds = true := h
    have hstep : dfaRun q (digitPairs (d :: ds) ++ t) =
        dfaRun (dfaStep St.D (decide (d = 1))) (digitPairs ds ++ t) := by
      rw [digitPairs_cons, List.cons_append, List.cons_append, run_cons, run_cons]
      rcases hq with rfl | rfl <;> rfl
    rw [hstep]
    cases hd : decide (d = 1) with
    | false =>
      rw [hd] at h'
      exact ih St.Nb t (Or.inr rfl) (by simpa using h')
    | true =>
      rw [hd] at h'
      exact ih St.N0 t (Or.inl rfl) (by simpa using h')

theorem run_natBits (n : ℕ) (t : List Bool) :
    dfaRun St.N0 (natBits n ++ t) = dfaRun St.SG t := by
  have h := run_pairs (Nat.digits 2 n) St.N0 (false :: t) (Or.inl rfl)
    (by simpa using lastOk_digits n true (Or.inr rfl))
  rw [natBits_append]
  exact h.trans rfl

theorem run_lit (l : ℕ × Bool) (t : List Bool) (q : St) (hq : q = St.A ∨ q = St.B) :
    dfaRun q (litBits l ++ t) = dfaRun St.B t := by
  have hq' : dfaStep q true = St.N0 := by
    rcases hq with rfl | rfl <;> rfl
  rw [litBits_append, run_cons, hq', run_natBits, run_cons, dfaStep_SG]

theorem run_lits (ls : List (ℕ × Bool)) :
    ∀ (q : St) (t : List Bool), (q = St.A ∨ q = St.B) →
      ∃ q', (q' = St.A ∨ q' = St.B) ∧ dfaRun q (ls.flatMap litBits ++ t) = dfaRun q' t := by
  induction ls with
  | nil => intro q t hq; exact ⟨q, hq, rfl⟩
  | cons l ls ih =>
    intro q t hq
    obtain ⟨q', hq', h⟩ := ih St.B t (Or.inr rfl)
    refine ⟨q', hq', ?_⟩
    rw [List.flatMap_cons, List.append_assoc, run_lit l _ q hq, h]

theorem run_clause (c : List (ℕ × Bool)) (t : List Bool) (q : St) (hq : q = St.A ∨ q = St.B) :
    dfaRun q (clauseBits c ++ t) = dfaRun St.A t := by
  obtain ⟨q', hq', h⟩ := run_lits c q (false :: t) hq
  rw [clauseBits_append, h, run_cons]
  rcases hq' with rfl | rfl <;> rfl

theorem run_formula (φ : List (List (ℕ × Bool))) (t : List Bool) :
    dfaRun St.A (formulaBits φ ++ t) = dfaRun St.A t := by
  induction φ with
  | nil => rfl
  | cons c φ ih => rw [formulaBits_cons, List.append_assoc, run_clause c _ St.A (Or.inl rfl), ih]

theorem run_formulaBits (φ : List (List (ℕ × Bool))) : dfaRun St.A (formulaBits φ) = St.A := by
  have h := run_formula φ []
  rwa [List.append_nil] at h

/-! #### Every accepted string is an encoded formula -/

/-- Strings read from state `A`: encoded formulas. -/
abbrev LA (s : List Bool) : Prop := ∃ φ : List (List (ℕ × Bool)), s = formulaBits φ

/-- Strings read from state `B`: the rest of a clause, then a formula. -/
abbrev LB (s : List Bool) : Prop :=
  ∃ (ls : List (ℕ × Bool)) (φ : List (List (ℕ × Bool))),
    s = ls.flatMap litBits ++ false :: formulaBits φ

/-- Strings read from state `SG`: a sign, the rest of a clause, then a formula. -/
abbrev LSG (s : List Bool) : Prop :=
  ∃ (b : Bool) (ls : List (ℕ × Bool)) (φ : List (List (ℕ × Bool))),
    s = b :: (ls.flatMap litBits ++ false :: formulaBits φ)

/-- Strings read while reading a variable number, with `lastOk b` on the remaining digits. -/
abbrev NatLang (b : Bool) (s : List Bool) : Prop :=
  ∃ ds : List ℕ, (∀ d ∈ ds, d < 2) ∧ lastOk b ds = true ∧
    ∃ (sb : Bool) (ls : List (ℕ × Bool)) (φ : List (List (ℕ × Bool))),
      s = digitPairs ds ++ false :: sb :: (ls.flatMap litBits ++ false :: formulaBits φ)

/-- Strings read from state `D`: a digit, then the rest of the number. -/
abbrev LD (s : List Bool) : Prop := ∃ (d : Bool) (r : List Bool), s = d :: r ∧ NatLang d r

/-- The strings accepted from each state. -/
def StLang : St → List Bool → Prop
  | .A, s => LA s
  | .B, s => LB s
  | .SG, s => LSG s
  | .N0, s => NatLang true s
  | .Nb, s => NatLang false s
  | .D, s => LD s
  | .Dead, _ => False

theorem natLang_step (b d : Bool) {ds : List ℕ} (hds : ∀ x ∈ ds, x < 2)
    (hlast : lastOk d ds = true) (sb : Bool) (ls : List (ℕ × Bool))
    (φ : List (List (ℕ × Bool))) :
    NatLang b (true :: d :: (digitPairs ds ++ false :: sb ::
      (ls.flatMap litBits ++ false :: formulaBits φ))) := by
  cases d with
  | false =>
    refine ⟨0 :: ds, ?_, ?_, sb, ls, φ, ?_⟩
    · intro x hx
      rcases List.mem_cons.1 hx with rfl | hx'
      · norm_num
      · exact hds x hx'
    · simpa [lastOk] using hlast
    · simp [digitPairs_cons]
  | true =>
    refine ⟨1 :: ds, ?_, ?_, sb, ls, φ, ?_⟩
    · intro x hx
      rcases List.mem_cons.1 hx with rfl | hx'
      · norm_num
      · exact hds x hx'
    · simpa [lastOk] using hlast
    · simp [digitPairs_cons]

theorem lang_of_run (s : List Bool) : ∀ q : St, dfaRun q s = St.A → StLang q s := by
  induction s with
  | nil =>
    intro q h
    have hq : q = St.A := h
    subst hq
    show LA []
    exact ⟨[], rfl⟩
  | cons b s ih =>
    intro q h
    have h' := ih (dfaStep q b) h
    cases q <;> cases b
    · -- A, false
      obtain ⟨φ, rfl⟩ := (h' : LA s)
      show LA _
      exact ⟨[] :: φ, (formulaBits_cons [] φ).symm⟩
    · -- A, true
      obtain ⟨ds, hds, hlast, sb, ls, φ, rfl⟩ := (h' : NatLang true s)
      show LA _
      refine ⟨((Nat.ofDigits 2 ds, sb) :: ls) :: φ, ?_⟩
      rw [lit_of_nat hds hlast, formulaBits_cons, clauseBits_append, List.flatMap_cons,
        List.append_assoc]
    · -- B, false
      obtain ⟨φ, rfl⟩ := (h' : LA s)
      show LB _
      exact ⟨[], φ, rfl⟩
    · -- B, true
      obtain ⟨ds, hds, hlast, sb, ls, φ, rfl⟩ := (h' : NatLang true s)
      show LB _
      refine ⟨(Nat.ofDigits 2 ds, sb) :: ls, φ, ?_⟩
      rw [lit_of_nat hds hlast, List.flatMap_cons, List.append_assoc]
    · -- N0, false
      obtain ⟨sb, ls, φ, rfl⟩ := (h' : LSG s)
      show NatLang true _
      exact ⟨[], by simp, rfl, sb, ls, φ, rfl⟩
    · -- N0, true
      obtain ⟨d, r, rfl, ds, hds, hlast, sb, ls, φ, rfl⟩ := (h' : LD s)
      show NatLang true _
      exact natLang_step true d hds hlast sb ls φ
    · -- D, false
      show LD _
      exact ⟨false, s, rfl, h'⟩
    · -- D, true
      show LD _
      exact ⟨true, s, rfl, h'⟩
    · -- Nb, false
      exact (h' : False).elim
    · -- Nb, true
      obtain ⟨d, r, rfl, ds, hds, hlast, sb, ls, φ, rfl⟩ := (h' : LD s)
      show NatLang false _
      exact natLang_step false d hds hlast sb ls φ
    · -- SG, false
      obtain ⟨ls, φ, rfl⟩ := (h' : LB s)
      show LSG _
      exact ⟨false, ls, φ, rfl⟩
    · -- SG, true
      obtain ⟨ls, φ, rfl⟩ := (h' : LB s)
      show LSG _
      exact ⟨true, ls, φ, rfl⟩
    · -- Dead, false
      exact (h' : False).elim
    · -- Dead, true
      exact (h' : False).elim

/-- The automaton accepts exactly the encodings of CNF formulas. -/
theorem accepts_iff (s : List Bool) : dfaRun St.A s = St.A ↔ ∃ φ, s = formulaBits φ := by
  constructor
  · intro h
    exact (lang_of_run s St.A h : LA s)
  · rintro ⟨φ, rfl⟩
    exact run_formulaBits φ

/-! #### The encoding is injective -/

theorem pairs_inj : ∀ (ds ds' : List ℕ), (∀ d ∈ ds, d < 2) → (∀ d ∈ ds', d < 2) →
    ∀ (t t' : List Bool), digitPairs ds ++ false :: t = digitPairs ds' ++ false :: t' →
      ds = ds' ∧ t = t'
  | [], [], _, _, t, t', h => ⟨rfl, by rw [digitPairs_nil] at h; simpa using h⟩
  | [], d' :: ds', _, _, t, t', h => by
    rw [digitPairs_nil, digitPairs_cons] at h
    simp at h
  | d :: ds, [], _, _, t, t', h => by
    rw [digitPairs_nil, digitPairs_cons] at h
    simp at h
  | d :: ds, d' :: ds', hds, hds', t, t', h => by
    rw [digitPairs_cons, digitPairs_cons] at h
    simp only [List.cons_append] at h
    obtain ⟨h1, h2⟩ := List.cons.inj (List.cons.inj h).2
    have hd := hds d (by simp)
    have hd' := hds' d' (by simp)
    have e : d = d' := by
      by_cases a : d = 1 <;> by_cases a' : d' = 1 <;> simp [a, a'] at h1 <;> omega
    obtain ⟨e2, e3⟩ := pairs_inj ds ds' (fun x hx => hds x (by simp [hx]))
      (fun x hx => hds' x (by simp [hx])) t t' h2
    exact ⟨by rw [e, e2], e3⟩

theorem nat_prefix {n n' : ℕ} {t t' : List Bool} (h : natBits n ++ t = natBits n' ++ t') :
    n = n' ∧ t = t' := by
  rw [natBits_append, natBits_append] at h
  obtain ⟨hd, ht⟩ := pairs_inj (Nat.digits 2 n) (Nat.digits 2 n')
    (fun d hd => Nat.digits_lt_base (by norm_num) hd)
    (fun d hd => Nat.digits_lt_base (by norm_num) hd) t t' h
  refine ⟨?_, ht⟩
  have h2 := congrArg (Nat.ofDigits (2 : ℕ)) hd
  rwa [Nat.ofDigits_digits, Nat.ofDigits_digits] at h2

theorem lit_prefix {l l' : ℕ × Bool} {t t' : List Bool} (h : litBits l ++ t = litBits l' ++ t') :
    l = l' ∧ t = t' := by
  rw [litBits_append, litBits_append] at h
  obtain ⟨h1, h2⟩ := nat_prefix (List.cons.inj h).2
  obtain ⟨h3, h4⟩ := List.cons.inj h2
  exact ⟨Prod.ext h1 h3, h4⟩

theorem lits_prefix : ∀ (ls ls' : List (ℕ × Bool)) (t t' : List Bool),
    ls.flatMap litBits ++ false :: t = ls'.flatMap litBits ++ false :: t' → ls = ls' ∧ t = t'
  | [], [], t, t', h => ⟨rfl, by simpa using h⟩
  | [], l' :: ls', t, t', h => by simp [litBits_append] at h
  | l :: ls, [], t, t', h => by simp [litBits_append] at h
  | l :: ls, l' :: ls', t, t', h => by
    simp only [List.flatMap_cons, List.append_assoc] at h
    obtain ⟨hl, hr⟩ := lit_prefix h
    obtain ⟨hls, ht⟩ := lits_prefix ls ls' t t' hr
    exact ⟨by rw [hl, hls], ht⟩

theorem clause_prefix {c c' : List (ℕ × Bool)} {t t' : List Bool}
    (h : clauseBits c ++ t = clauseBits c' ++ t') : c = c' ∧ t = t' := by
  rw [clauseBits_append, clauseBits_append] at h
  exact lits_prefix c c' t t' h

theorem formulaBits_inj : ∀ (φ φ' : List (List (ℕ × Bool))), formulaBits φ = formulaBits φ' → φ = φ'
  | [], [], _ => rfl
  | [], c' :: φ', h => by
    rw [formulaBits_nil, formulaBits_cons, clauseBits_append] at h
    simp at h
  | c :: φ, [], h => by
    rw [formulaBits_nil, formulaBits_cons, clauseBits_append] at h
    simp at h
  | c :: φ, c' :: φ', h => by
    rw [formulaBits_cons, formulaBits_cons] at h
    obtain ⟨hc, hr⟩ := clause_prefix h
    rw [hc, formulaBits_inj φ φ' hr]

/-! #### Correctness of the repair step -/

theorem repair_spec (s : List Bool) :
    ∃ φ, repair s = formulaBits φ ∧ (s ∈ SatLang ↔ SatCNF φ) := by
  unfold repair
  by_cases h : dfaRun St.A s = St.A
  · obtain ⟨φ, hφ⟩ := (accepts_iff s).1 h
    refine ⟨φ, by rw [repairIte_pos h, hφ], ?_⟩
    constructor
    · rintro ⟨φ', hφ', hsat⟩
      rw [hφ] at hφ'
      rwa [formulaBits_inj φ φ' hφ']
    · intro hsat
      exact ⟨φ, hφ, hsat⟩
  · refine ⟨[[]], by rw [repairIte_neg h]; rfl, ?_⟩
    constructor
    · rintro ⟨φ', hφ', _⟩
      exact absurd ((accepts_iff s).2 ⟨φ', hφ'⟩) h
    · rintro ⟨σ, hσ⟩
      obtain ⟨l, hl, _⟩ := hσ [] (by simp)
      simp at hl

/-! #### The repair machine -/

section Machine
open Turing

/-- Labels of the repair machine. -/
inductive Lbl
  | scan | flush | clear
  deriving DecidableEq

instance : Fintype Lbl :=
  Fintype.ofList [Lbl.scan, Lbl.flush, Lbl.clear] (fun x => by cases x <;> simp)

def program : Lbl → TM2.Stmt (fun _ : Bool => Bool) Lbl (St × Option Bool)
  | .scan =>
    .pop false (fun s o => (s.1, o)) <|
      .branch (fun s => s.2.isSome)
        (.push true (fun s => s.2.getD false) <|
          .load (fun s => (dfaStep s.1 (s.2.getD false), s.2)) <| .goto (fun _ => .scan))
        (.goto (fun s => if s.1 = St.A then .flush else .clear))
  | .flush =>
    .pop true (fun s o => (s.1, o)) <|
      .branch (fun s => s.2.isSome)
        (.push false (fun s => s.2.getD false) <| .goto (fun _ => .flush))
        (.load (fun _ => (St.A, none)) .halt)
  | .clear =>
    .pop true (fun s o => (s.1, o)) <|
      .branch (fun s => s.2.isSome)
        (.goto (fun _ => .clear))
        (.push false (fun _ => false) <| .load (fun _ => (St.A, none)) .halt)

abbrev machine : FinTM2 where
  K := Bool
  k₀ := false
  k₁ := false
  Γ := fun _ => Bool
  Λ := Lbl
  main := Lbl.scan
  σ := St × Option Bool
  initialState := (St.A, none)
  m := program

def cfg (label : Option Lbl) (state : St × Option Bool) (input aux : List Bool) :
    machine.Cfg :=
  ⟨label, state, fun (k : Bool) => cond k aux input⟩

abbrev advance : Option machine.Cfg → Option machine.Cfg :=
  fun s => s.bind machine.step

theorem cfg_eq {l : Option Lbl} {s : St × Option Bool} {t : ∀ k, List (machine.Γ k)}
    {xs ys : List Bool} (hx : t false = xs) (hy : t true = ys) :
    (⟨l, s, t⟩ : machine.Cfg) = cfg l s xs ys := by
  unfold cfg
  congr 1
  funext k
  cases k <;> assumption

theorem scan_cons (q : St) (o : Option Bool) (b : Bool) (xs acc : List Bool) :
    advance (some (cfg (some Lbl.scan) (q, o) (b :: xs) acc)) =
      some (cfg (some Lbl.scan) (dfaStep q b, some b) xs (b :: acc)) := by
  apply congrArg some
  apply cfg_eq <;> rfl

theorem scan_end (q : St) (o : Option Bool) (acc : List Bool) :
    advance (some (cfg (some Lbl.scan) (q, o) [] acc)) =
      some (cfg (some (if q = St.A then Lbl.flush else Lbl.clear)) (q, none) [] acc) := by
  apply congrArg some
  apply cfg_eq <;> rfl

theorem flush_cons (v : St × Option Bool) (b : Bool) (xs acc : List Bool) :
    advance (some (cfg (some Lbl.flush) v xs (b :: acc))) =
      some (cfg (some Lbl.flush) (v.1, some b) (b :: xs) acc) := by
  apply congrArg some
  apply cfg_eq <;> rfl

theorem flush_nil (v : St × Option Bool) (xs : List Bool) :
    advance (some (cfg (some Lbl.flush) v xs [])) = some (cfg none (St.A, none) xs []) := by
  apply congrArg some
  apply cfg_eq <;> rfl

theorem clear_cons (v : St × Option Bool) (b : Bool) (xs acc : List Bool) :
    advance (some (cfg (some Lbl.clear) v xs (b :: acc))) =
      some (cfg (some Lbl.clear) (v.1, some b) xs acc) := by
  apply congrArg some
  apply cfg_eq <;> rfl

theorem clear_nil (v : St × Option Bool) (xs : List Bool) :
    advance (some (cfg (some Lbl.clear) v xs [])) =
      some (cfg none (St.A, none) (false :: xs) []) := by
  apply congrArg some
  apply cfg_eq <;> rfl

theorem scan_run (xs acc : List Bool) (q : St) (o : Option Bool) :
    advance^[xs.length + 1] (some (cfg (some Lbl.scan) (q, o) xs acc)) =
      some (cfg (some (if dfaRun q xs = St.A then Lbl.flush else Lbl.clear)) (dfaRun q xs, none)
        [] (xs.reverse ++ acc)) := by
  induction xs generalizing q o acc with
  | nil => exact scan_end q o acc
  | cons b xs ih =>
    rw [List.length_cons, Function.iterate_succ_apply, scan_cons, ih, run_cons,
      List.reverse_cons, List.append_assoc]
    rfl

theorem flush_run (acc xs : List Bool) (v : St × Option Bool) :
    advance^[acc.length + 1] (some (cfg (some Lbl.flush) v xs acc)) =
      some (cfg none (St.A, none) (acc.reverse ++ xs) []) := by
  induction acc generalizing xs v with
  | nil => simpa using flush_nil v xs
  | cons b acc ih =>
    rw [List.length_cons, Function.iterate_succ_apply, flush_cons, ih]
    simp

theorem clear_run (acc xs : List Bool) (v : St × Option Bool) :
    advance^[acc.length + 1] (some (cfg (some Lbl.clear) v xs acc)) =
      some (cfg none (St.A, none) (false :: xs) []) := by
  induction acc generalizing v with
  | nil => simpa using clear_nil v xs
  | cons b acc ih =>
    rw [List.length_cons, Function.iterate_succ_apply, clear_cons, ih]

/-- The repair step runs in at most `2|s| + 2` steps of a two-stack machine. -/
theorem computable : PolyTimeComputable repair := by
  refine ⟨{ tm := machine, inputAlphabet := Equiv.refl Bool, outputAlphabet := Equiv.refl Bool,
            time := Polynomial.X + Polynomial.X + 2, outputsFun := ?_ }⟩
  intro xs
  let k := xs.length + 1
  refine ⟨⟨k + k, ?_⟩, ?_⟩
  · have first := scan_run xs [] St.A none
    simp only [List.append_nil] at first
    have hi : initList machine xs = cfg (some Lbl.scan) (St.A, none) xs [] := by
      apply cfg_eq <;> rfl
    have ho : haltList machine (repair xs) = cfg none (St.A, none) (repair xs) [] := by
      apply cfg_eq <;> rfl
    change advance^[k + k] (some (initList machine (xs.map id))) =
      some (haltList machine ((repair xs).map id))
    rw [List.map_id, List.map_id, hi, ho, Function.iterate_add_apply, first]
    by_cases h : dfaRun St.A xs = St.A
    · have last := flush_run xs.reverse [] (dfaRun St.A xs, none)
      simp only [List.append_nil, List.length_reverse, List.reverse_reverse] at last
      rw [repairIte_pos h, last, repair, repairIte_pos h]
    · have last := clear_run xs.reverse [] (dfaRun St.A xs, none)
      simp only [List.length_reverse] at last
      rw [repairIte_neg h, last, repair, repairIte_neg h]
  · simp [k, bitStringEncoding]
    omega

end Machine

/-- A reduction to `SatLang` followed by the repair step outputs a well-formed CNF encoding on
every input, satisfiable exactly for members of the original language. -/
theorem cookLevin_wellFormed (comp : Iris.PolyTime.TM2Composition)
    (cook : Iris.PolyTime.CookLevin) (L : Set (List Bool)) (hL : InNP L) :
    ∃ f : List Bool → List Bool, PolyTimeComputable f ∧
      ∀ x, ∃ φ, f x = formulaBits φ ∧ (x ∈ L ↔ SatCNF φ) := by
  obtain ⟨g, ⟨mg⟩, hg⟩ := cook.2 L hL
  obtain ⟨mr⟩ := computable
  refine ⟨repair ∘ g, comp mg mr, ?_⟩
  intro x
  obtain ⟨φ, h1, h2⟩ := repair_spec (g x)
  exact ⟨φ, h1, (hg x).trans h2⟩

end Iris.FormulaRepair
