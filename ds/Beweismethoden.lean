import Mathlib
/-
  Beweismethoden mit Lean
  =======================
  Zum Kapitel "Beweise" der Vorlesung Diskrete Strukturen.

  Lean ist eine Programmiersprache, die Beweise Schritt für Schritt überprüft.
  In dieser Datei üben Sie die wichtigsten Beweismethoden: direkter Beweis,
  Kontraposition, Widerspruch, Gegenbeispiel, Fallunterscheidung, Äquivalenz
  und vollständige Induktion. Zu jeder Methode steht zuerst die Idee und wie man
  den Beweis auf Papier aufschreibt, danach die Umsetzung in Lean.
  Vorkenntnisse in Lean brauchen Sie nicht.

  So geht es:
    🏁  Scrollen Sie nach unten zur Flagge 🏁. Dort geht es los.
    👀  Zu jeder Methode gibt es zuerst Beispiele. Klicken Sie in die Zeilen eines
        Beweises: Rechts sehen Sie, was gerade bekannt ist und was noch zu zeigen ist (⊢).
    ✏️  In den Aufgaben ersetzen Sie `sorry` durch Ihren Beweis.
    💡  Hängen Sie fest? Unter jeder Aufgabe steht eine Zeile wie  -- #tipp 1 1
        Löschen Sie die zwei Striche am Anfang, dann erscheint rechts ein Tipp.
        #tipp 1 1 2 gibt Tipp 2, #tipp 1 1 3 die Lösung dieser Aufgabe.
    ✅  Ganz unten steht die Prüfstation. Sie zeigt, welche Aufgaben noch offen sind.

  Beim ersten Öffnen lädt der Editor die Mathematik-Bibliothek Mathlib.
  Das kann ein bis zwei Minuten dauern.

  Das Zeichen ⊢ (lies: "zeige")
    Rechts zeigt Lean den Stand des Beweises, zum Beispiel
        n : ℕ
        hn : gerade n
        ⊢ gerade (n + 2)
    Oberhalb von ⊢ stehen die Voraussetzungen, die Sie benutzen dürfen.
    Hinter ⊢ steht das Ziel, also das, was noch zu zeigen ist.
    Auf Papier: "Sei n eine natürliche Zahl und n gerade. Zu zeigen: n + 2 ist gerade."
-/


/- ⚙️ Werkzeuge für Tipps und Prüfstation (bitte nicht ändern). Weiter unten bei 🏁 geht es los! -/
open Lean Elab Command in
def daten (marke : String) : CommandElabM (Option String) := do
  let z? := ((← getFileMap).source.splitOn "\n").find? (·.startsWith marke)
  return z?.map fun z => String.ofList ((z.toList.drop marke.length).map fun c => if c == '¶' then '\n' else Char.ofNat (c.toNat - 1))
open Lean Elab Command in
elab "#tipp " m:num a:num s:(num)? : command => do
  match ← daten s!"⟦{m.getNat} {a.getNat} {(s.map (·.getNat)).getD 1}⟧ " with
  | some t => logInfo t
  | none => logWarning "Diesen Tipp gibt es nicht."
@[widget_module] def linkWidget : Lean.Widget.Module where
  javascript := "import * as React from 'react'; export default (p) => React.createElement('a', {href: p.url, target: '_blank'}, p.text)"
open Lean Elab Command in
elab "#prüfe " ids:ident* : command => do
  let some d ← daten "⟦0⟧ " | logWarning "Prüfdaten fehlen."
  let teile : List String := d.splitOn "|"
  let (soll, erfolg) := (teile.getD 0 "", teile.getD 1 "")
  if ids.toList.map (·.getId.toString) != soll.splitOn " " then
    logWarning "⚠️ Die Zeile #prüfe wurde verändert. Bitte die Datei neu öffnen."; return
  let mut offen := #[]
  for id in ids do
    if (← getEnv).find? id.getId |>.isNone then offen := offen.push s!"{id.getId} (fehlt)"
    else if (← Lean.collectAxioms id.getId).contains ``sorryAx then offen := offen.push s!"{id.getId}"
  if offen.isEmpty then
    logInfo m!"✅ {erfolg}"
    if let some url := teile[2]? then
      let props := Json.mkObj [("url", toJson url), ("text", toJson "▶ Hier klicken: weiter zur nächsten Mission")]
      logInfo (.ofWidget { id := ``linkWidget, javascriptHash := linkWidget.javascriptHash, props := pure props } m!"{url}")
  else logWarning m!"⏳ Noch nicht alles bewiesen.\nNoch offen: {", ".intercalate offen.toList}"

/- ═════════════════════════════════════════════════════════════
   🏁 START: Hier geht es los!
   ═════════════════════════════════════════════════════════════ -/

/- ─────────────────────────────────────────────────────────────
  Spickzettel: alle Lean-Befehle dieser Datei
──────────────────────────────────────────────────────────────── -/
/-
  Die Befehle werden in den Abschnitten unten an Beispielen erklärt.
  Hier zum Nachschlagen:

  Voraussetzungen und Ziel
    intro h              "Sei F erfüllt": aus dem Ziel F → G wird die Voraussetzung h : F, Ziel G
    obtain ⟨x, hx⟩ := h  aus h : ∃ x, P x das x herausholen, hx : P x
    use 5                bei einem Ziel ∃ x, P x den Zeugen x = 5 angeben, Ziel ist dann P 5
    exact ⟨5, ...⟩       dasselbe in einem Schritt: Zeuge und Beweis zusammen
    exact h              das Ziel ist genau die Voraussetzung h, fertig
    have h2 : A := ...   eine Zwischenbehauptung A beweisen und als h2 merken

  Umschreiben und Rechnen
    rw [h]               umschreiben (rewrite), siehe Abschnitt 1
    ring                 beweist Gleichungen, die nur durch Ausmultiplizieren und
                         Zusammenfassen folgen, z.B. (a + b)² = a² + 2ab + b²
    omega                beweist Gleichungen und Ungleichungen mit +, −, Vielfachen,
                         / und % und findet Widersprüche darin, z.B. 2a = 2b + 1
    norm_num             rechnet mit konkreten Zahlen, z.B. 40² + 40 + 41 = 41 · 41
    nlinarith            wie omega, kann aber auch mit Produkten wie z · z umgehen
    simp                 vereinfacht mit bekannten Regeln, z.B. 0 · 1 = 0
    subst hk             ersetzt mit hk : n = 2 * k überall n durch 2 * k

  Fälle und Widersprüche
    contrapose           aus dem Ziel F → G wird ¬G → ¬F (Abschnitt 2)
    rcases h with h1 | h2   aus h : A ∨ B werden zwei Fälle (Abschnitt 5)
    left / right         bei einem Ziel A ∨ B zeigt man A bzw. B
    constructor          teilt ein Ziel A ↔ B in zwei Richtungen (Abschnitt 6)
    contradiction        fertig, wenn zwei Voraussetzungen sich widersprechen (A und ¬A)
    induction n with     vollständige Induktion (Abschnitt 7)

  Schreibweisen
    theorem name (n : ℕ) : Aussage := by   ein Satz mit Namen, danach folgt der Beweis
    def gerade (n : ℕ) : Prop := ...        eine Definition (hier: was "gerade" heißt)
    by                   leitet einen Beweis aus Befehlen ein, auch mitten in einer Zeile
    befehl1; befehl2     zwei Befehle in einer Zeile, nacheinander ausgeführt
    ·                    Spiegelstrich: beginnt den Beweis eines Falls oder einer Richtung
    rfl                  "ist offensichtlich gleich", z.B. 2 = 2 * 1
    a ∣ b                a teilt b (eigenes Zeichen ∣, nicht der senkrechte Strich |)
    n % 2                Rest von n bei Division durch 2
    ¬A, A ∧ B, A ∨ B     nicht A, A und B, A oder B
    A → B, A ↔ B         wenn A dann B, A genau dann wenn B
    ∀ n, ...  ∃ n, ...   für alle n gilt ..., es gibt ein n mit ...

  Sätze aus Mathlib
    Mathlib ist eine große Sammlung bewiesener Sätze. Man ruft sie mit ihrem Namen auf,
    wie eine Formel aus der Formelsammlung:
    Nat.Prime.dvd_of_dvd_pow   teilt eine Primzahl p die Zahl aⁿ, dann teilt p auch a
    Nat.prime_two, Nat.prime_three   2 bzw. 3 ist eine Primzahl
    irrational_sqrt_two        √2 ist irrational
    le_or_gt 0 z               0 ≤ z oder 0 > z
    mul_add                    a · (b + c) = a · b + a · c
    pow_succ                   a^(n+1) = a^n · a
    Finset.sum_range_succ      von der Summe den letzten Summanden abspalten
-/

/- ─────────────────────────────────────────────────────────────
  Werkzeugkasten: gerade und ungerade Zahlen
──────────────────────────────────────────────────────────────── -/
/-
  Wir arbeiten mit natürlichen Zahlen ℕ = {0, 1, 2, ...}.
  Eine Zahl n ist gerade, wenn es ein k gibt mit n = 2k, und ungerade, wenn n = 2k + 1.
  "Es gibt ein k" schreibt man in Lean als ∃ k.
-/
def gerade (n : ℕ) : Prop := ∃ k, n = 2 * k
def ungerade (n : ℕ) : Prop := ∃ k, n = 2 * k + 1

/-
  Jede Zahl ist gerade oder ungerade. Das beweist man mit vollständiger Induktion
  (Abschnitt 7). Sie müssen den Beweis jetzt noch nicht lesen, er benutzt aber
  nur Befehle, die Sie in dieser Datei kennenlernen.
-/
theorem gerade_oder_ungerade (n : ℕ) : gerade n ∨ ungerade n := by
  induction n with
  | zero =>
    left
    rw [gerade]
    use 0
  | succ n ih =>
    rcases ih with hg | hu
    · right
      rw [gerade] at hg
      obtain ⟨k, hk⟩ := hg
      rw [ungerade]
      use k
      rw [hk]
    · left
      rw [ungerade] at hu
      obtain ⟨k, hk⟩ := hu
      rw [gerade]
      use k + 1
      rw [hk]
      ring

/- ═════════════════════════════════════════════════════════════
   1. Direkter Beweis
   ═════════════════════════════════════════════════════════════
  Die Idee: Man will zeigen "Wenn F gilt, dann gilt G", kurz F → G.
  Dazu nimmt man F als gegeben an und folgert daraus Schritt für Schritt G.
  Jeder Schritt benutzt nur F, Definitionen und schon bewiesene Aussagen.

  Auf Papier:  Sei F erfüllt. ... Also gilt G.

  Beispiel: Ist n durch 10 teilbar, dann ist n gerade.
    Beweis: Sei n durch 10 teilbar. Dann gibt es ein u mit n = 10u.
    Also ist n = 2 · (5u). Mit k = 5u gilt n = 2k, also ist n gerade.

  In Lean geht man genau diese Schritte, einen nach dem anderen:
    intro h              "Sei F erfüllt": die Voraussetzung bekommt den Namen h
    obtain ⟨u, hu⟩ := h  das u aus h herausholen, hu ist die Gleichung n = 10 * u
    rw [gerade]          im Ziel die Definition einsetzen: ⊢ ∃ k, n = 2 * k
    exact ⟨5 * u, by rw [hu]; ring⟩   für k den Zeugen 5 * u angeben, n = 10 * u einsetzen, nachrechnen
  Klicken Sie nach jeder Zeile rechts auf den Zustand: Sie sehen, wie aus der
  Voraussetzung oben und dem Ziel unten Schritt für Schritt ein Beweis wird.

  Der wichtigste Befehl: rw
  rw steht für "rewrite", also "umschreiben". In den eckigen Klammern steht,
  womit umgeschrieben wird:
    eine Gleichung, z.B. hu : n = 10 * u    rw [hu] ersetzt jedes n durch 10 * u
    eine Definition, z.B. gerade            rw [gerade] ersetzt "gerade n" durch "∃ k, n = 2 * k"
  rw ersetzt immer die linke Seite durch die rechte.
  Mehrere Umschreibungen hintereinander schreibt man in eine Klammer: rw [hx, hy]

  Ohne "at" schreibt rw das Ziel um (die Zeile mit ⊢).
  Mit "at" schreibt es stattdessen eine Voraussetzung um:
    rw [gerade]          Ziel:          ⊢ gerade n     wird  ⊢ ∃ k, n = 2 * k
    rw [gerade] at h     Voraussetzung: h : gerade a   wird  h : ∃ k, a = 2 * k
    rw [gerade] at ha hb beides auf einmal in ha und hb
  Danach holt obtain ⟨x, hx⟩ := h das x heraus, und hx ist die Gleichung a = 2 * x.
  Zu den Namen: Voraussetzungen heißen in Lean meist h (für "Hypothese").
  hx ist die Hypothese über x, hk die über k, hu die über u und so weiter.
  Die Namen kann man frei wählen, das h davor ist nur eine Gewohnheit.
  So braucht man es in Aufgabe 1.1, wo gerade a und gerade b vorausgesetzt sind.
  Steht nach dem Umschreiben links und rechts dasselbe, ist das Ziel automatisch bewiesen.

  Im Beispiel kommt noch ring dazu. Nach rw [hu] ist das Ziel 10 * u = 2 * (5 * u).
  ring rechnet beide Seiten aus wie in der Schule (ausmultiplizieren, zusammenfassen)
  und sieht, dass sie gleich sind.
-/

-- Beispiel: Ist n durch 10 teilbar, dann ist n gerade.
theorem zehn_gerade (n : ℕ) : 10 ∣ n → gerade n := by
  intro h                  -- Sei n durch 10 teilbar.
  obtain ⟨u, hu⟩ := h      -- Dann gibt es u mit n = 10 * u.
  rw [gerade]              -- Zu zeigen: es gibt ein k mit n = 2 * k.
  exact ⟨5 * u, by rw [hu]; ring⟩  -- Also n = 10u = 2 * (5u), d.h. n ist gerade.

/-
  Zwei Voraussetzungen: Pfeil statt "und"
    Auf Papier: "Sind a und b gerade, dann ist a + b gerade."
    Als Formel wäre das  gerade a ∧ gerade b → gerade (a + b).
    In Lean schreibt man es meist mit zwei Pfeilen:
        gerade a → gerade b → gerade (a + b)
    Gelesen: "Ist a gerade, dann gilt: Ist b gerade, dann ist a + b gerade."
    Das bedeutet dasselbe. Beide Formeln sind logisch äquivalent,
    das kann man mit einer Wahrheitstabelle nachprüfen.
    Der Vorteil in Lean: intro ha hb nimmt beide Voraussetzungen nacheinander an.
    Man muss kein ∧ auseinandernehmen.
-/

-- ✏️ Aufgabe 1.1: Sind a und b gerade, dann ist a + b gerade.
theorem summe_gerade (a b : ℕ) : gerade a → gerade b → gerade (a + b) := by
  sorry
-- #tipp 1 1

-- Beispiel: Ist n gerade, dann ist n² gerade.
theorem quadrat_gerade (n : ℕ) : gerade n → gerade (n ^ 2) := by
  intro h
  rw [gerade] at h
  obtain ⟨k, hk⟩ := h       -- n = 2k
  rw [gerade]
  use 2 * k ^ 2             -- n² = 4k² = 2 · (2k²)
  rw [hk]
  ring

-- ✏️ Aufgabe 1.2: Ist n ungerade, dann ist n² + n gerade.
theorem quadrat_plus_gerade (n : ℕ) : ungerade n → gerade (n ^ 2 + n) := by
  sorry
-- #tipp 1 2

/- ═════════════════════════════════════════════════════════════
   2. Kontraposition
   ═════════════════════════════════════════════════════════════
  Die Idee: Statt F → G zeigt man ¬G → ¬F ("Wenn G nicht gilt, dann gilt F nicht").
  Beides ist gleichwertig: Führt F immer zu G, dann kann F nicht gelten, wenn G
  falsch ist. Und umgekehrt. Das lohnt sich, wenn ¬G leichter zu benutzen ist als F.

  Auf Papier:  Wir zeigen die Kontraposition. Sei G nicht erfüllt. ... Also gilt F nicht.

  Beispiel: Ist n² ungerade, dann ist n ungerade.
    Direkt ist das unhandlich, denn aus n² = 2m + 1 erfährt man wenig über n.
    Beweis durch Kontraposition: Sei n nicht ungerade, also gerade, n = 2k.
    Dann ist n² = 4k² = 2 · (2k²) gerade, also nicht ungerade.

  In Lean ist das der ERSTE Schritt, noch vor intro:
    contrapose      macht aus dem Ziel F → G das Ziel ¬G → ¬F
  Danach geht es weiter wie beim direkten Beweis: intro h  heißt jetzt "Sei ¬G erfüllt".

  Neu im Beispiel ist omega. omega kann mit +, −, Vielfachen wie 2 * k, Division /
  und Rest % rechnen. Es beweist damit Gleichungen und Ungleichungen und erkennt
  Widersprüche. Im Beispiel steht am Ende  hm : 2 · (2k²) = 2m + 1.
  Links steht eine gerade Zahl, rechts eine ungerade. omega sieht, dass das nicht
  sein kann, und beendet den Beweis. Den Ausdruck k² behandelt omega dabei wie
  eine einzige unbekannte Zahl. Ausmultiplizieren kann es nicht, dafür nimmt man ring.

  Im Beispiel wird aus "n ist nicht ungerade" die Aussage "n ist gerade".
  Warum das stimmt, zeigt dieser Satz. Er ist selbst eine kleine Fallunterscheidung:
-/
theorem gerade_von_nicht_ungerade (n : ℕ) : ¬ ungerade n → gerade n := by
  intro h                                       -- Sei n nicht ungerade.
  rcases gerade_oder_ungerade n with hg | hu    -- n ist gerade oder ungerade.
  · exact hg                                    -- Fall gerade: fertig.
  · contradiction                               -- Fall ungerade: widerspricht h.

-- Beispiel: Ist n² ungerade, dann ist n ungerade.
theorem quadrat_ungerade (n : ℕ) : ungerade (n ^ 2) → ungerade n := by
  contrapose                       -- Ziel jetzt: ¬ ungerade n → ¬ ungerade (n ^ 2)
  intro h                          -- Sei n nicht ungerade.
  have hg : gerade n := gerade_von_nicht_ungerade n h   -- Dann ist n gerade.
  rw [gerade] at hg
  obtain ⟨k, hk⟩ := hg             -- n = 2k
  intro hu                         -- Angenommen, n² wäre doch ungerade:
  rw [ungerade] at hu
  obtain ⟨m, hm⟩ := hu             -- hm : n² = 2m + 1
  have h2 : (2 * k) ^ 2 = 2 * (2 * k ^ 2) := by ring   -- (2k)² = 4k² = 2 · (2k²)
  rw [hk, h2] at hm                -- hm : 2 · (2k²) = 2m + 1, links gerade, rechts ungerade
  omega                            -- Das geht nicht: Widerspruch.

-- ✏️ Aufgabe 2.1: Ist n³ ungerade, dann ist n ungerade.
theorem kubik_ungerade (n : ℕ) : ungerade (n ^ 3) → ungerade n := by
  sorry
-- #tipp 2 1

-- ✏️ Aufgabe 2.2: Ist n · m nicht durch 3 teilbar, dann ist n nicht durch 3 teilbar.
theorem nicht_drei (n m : ℕ) : ¬ 3 ∣ n * m → ¬ 3 ∣ n := by
  sorry
-- #tipp 2 2

/- ═════════════════════════════════════════════════════════════
   3. Beweis durch Widerspruch
   ═════════════════════════════════════════════════════════════
  Die Idee: Um A zu zeigen, nimmt man an, A wäre falsch, und folgert daraus
  etwas, das sicher nicht stimmt, z.B. n + 1 ≤ n. Dann war die Annahme falsch,
  also gilt A. Anders als bei der Kontraposition muss man vorher nicht wissen,
  welcher Widerspruch herauskommt.

  Auf Papier:  Angenommen, A gilt nicht. ... Widerspruch! Also gilt A.

  Beispiel: Es gibt keine größte natürliche Zahl.
    Beweis: Angenommen, n wäre die größte natürliche Zahl. Dann wäre auch
    n + 1 ≤ n. Das ist falsch. Widerspruch!

  In Lean ist ¬A dasselbe wie "aus A folgt etwas Falsches".
    intro h      Annahme A (das Gegenteil der Behauptung ¬A)
    omega        findet den Widerspruch in Rechnungen
-/

-- Beispiel: Es gibt keine größte natürliche Zahl.
theorem keine_groesste : ¬ ∃ n : ℕ, ∀ m : ℕ, m ≤ n := by
  intro h                  -- Angenommen, es gibt ein größtes n.
  obtain ⟨n, hn⟩ := h      -- Für alle m gilt m ≤ n.
  have h1 := hn (n + 1)    -- Dann auch n + 1 ≤ n.
  omega                    -- Widerspruch!

-- ✏️ Aufgabe 3.1: Es gibt keine natürliche Zahl, die kleiner als alle natürlichen Zahlen ist.
theorem keine_kleiner_als_alle : ¬ ∃ n : ℕ, ∀ m : ℕ, n < m := by
  sorry
-- #tipp 3 1

/-
  Der berühmteste Widerspruchsbeweis: √2 ist irrational.
  Mathlib kennt den Satz schon:
-/
theorem wurzel_zwei : Irrational (Real.sqrt 2) := irrational_sqrt_two

/-
  Die Beweisidee: Angenommen, √2 = p/q als gekürzter Bruch. Dann ist p² = 2q².
  Also ist p² gerade und damit auch p, etwa p = 2r. Einsetzen gibt 4r² = 2q²,
  also q² = 2r², also ist auch q gerade. Dann war der Bruch nicht gekürzt. Widerspruch!
  Der Kern des Beweises: Aus p² = 2q² folgt, dass 2 ein Teiler von p ist.
  Dafür braucht man: Teilt eine Primzahl p², dann teilt sie p.
-/
-- Beispiel: Teilt 3 die Zahl p², dann teilt 3 auch p.
theorem drei_teilt (p : ℕ) (h : 3 ∣ p ^ 2) : 3 ∣ p :=
  Nat.Prime.dvd_of_dvd_pow Nat.prime_three h

-- ✏️ Aufgabe 3.2: Aus p² = 2q² folgt 2 ∣ p.
theorem zwei_teilt (p q : ℕ) (h : p ^ 2 = 2 * q ^ 2) : 2 ∣ p := by
  sorry
-- #tipp 3 2

/- ═════════════════════════════════════════════════════════════
   4. Gegenbeispiel
   ═════════════════════════════════════════════════════════════
  Die Idee: Eine Aussage "für alle n gilt P(n)" ist falsch, sobald es ein einziges n
  gibt, für das P(n) nicht gilt. Umgekehrt beweisen noch so viele Beispiele, für die
  es stimmt, gar nichts (siehe das Beispiel unten).

  Auf Papier:  Die Aussage ist falsch, denn für n = 2 gilt ... nicht.

  In Lean:
    intro h              angenommen, es gilt für alle n
    have h1 := h 40      dann auch für n = 40
    norm_num at h1       rechnet h1 aus und findet den Widerspruch
-/

-- Beispiel: n² + n + 41 ist nicht für alle n eine Primzahl (für n = 0, ..., 39 schon!).
theorem nicht_immer_prim : ¬ ∀ n : ℕ, Nat.Prime (n ^ 2 + n + 41) := by
  intro h
  have h1 := h 40          -- 40² + 40 + 41 = 1681 = 41 · 41
  norm_num at h1

-- ✏️ Aufgabe 4.1: Widerlegen Sie: Für alle n gilt n² < 2ⁿ.
theorem nicht_immer_kleiner : ¬ ∀ n : ℕ, n ^ 2 < 2 ^ n := by
  sorry
-- #tipp 4 1

-- ✏️ Aufgabe 4.2: Widerlegen Sie: Ist n gerade, dann ist auch n / 2 gerade.
theorem nicht_immer_halb : ¬ ∀ n : ℕ, gerade n → gerade (n / 2) := by
  sorry
-- #tipp 4 2

/- ═════════════════════════════════════════════════════════════
   5. Fallunterscheidung
   ═════════════════════════════════════════════════════════════
  Die Idee: Man zerlegt die Situation in Fälle, die zusammen alle Möglichkeiten
  abdecken, z.B. "n ist gerade" und "n ist ungerade". Gilt die Behauptung in
  jedem Fall, dann gilt sie immer. Wichtig: keinen Fall vergessen.

  Auf Papier:  Fall 1: n ist gerade. ... Fall 2: n ist ungerade. ...
               In beiden Fällen gilt die Behauptung.

  In Lean:
    rcases (Fall A ∨ Fall B) with h | h    teilt den Beweis in zwei Fälle
    ·                                        leitet den Beweis eines Falls ein
-/

-- Beispiel: Für jede ganze Zahl z gilt z² ≥ 0.
theorem quadrat_nichtnegativ (z : ℤ) : 0 ≤ z ^ 2 := by
  rcases le_or_gt 0 z with h | h
  · nlinarith      -- Fall z ≥ 0: Produkt zweier nichtnegativer Zahlen
  · nlinarith      -- Fall z < 0: Produkt zweier negativer Zahlen ist positiv

-- Beispiel: n · (n + 1) ist gerade. Fälle: n gerade oder n ungerade.
theorem produkt_gerade (n : ℕ) : gerade (n * (n + 1)) := by
  rcases gerade_oder_ungerade n with ⟨k, hk⟩ | ⟨k, hk⟩
  · exact ⟨k * (2 * k + 1), by subst hk; ring⟩       -- n = 2k:     2k(2k+1) = 2 · k(2k+1)
  · exact ⟨(2 * k + 1) * (k + 1), by subst hk; ring⟩ -- n = 2k + 1: (2k+1)(2k+2) = 2 · (2k+1)(k+1)

-- ✏️ Aufgabe 5.1: n² + 3n ist gerade.
theorem quadrat_plus_drei (n : ℕ) : gerade (n ^ 2 + 3 * n) := by
  rcases gerade_oder_ungerade n with ⟨k, hk⟩ | ⟨k, hk⟩
  · sorry
  · sorry
-- #tipp 5 1

/- ═════════════════════════════════════════════════════════════
   6. Äquivalenzen
   ═════════════════════════════════════════════════════════════
  Die Idee: F ⟺ G ("F genau dann, wenn G") bedeutet F ⟹ G und G ⟹ F.
  Man beweist also zwei Implikationen, jede mit einer der Methoden von oben.

  Auf Papier:  "⟹": Sei F erfüllt. ... Also gilt G.
               "⟸": Sei G erfüllt. ... Also gilt F.

  In Lean:
    constructor     teilt das Ziel F ↔ G in die zwei Richtungen
    n % 2           Rest bei Division durch 2
-/

-- Beispiel: n ist genau dann gerade, wenn n bei Division durch 2 den Rest 0 lässt.
theorem gerade_iff (n : ℕ) : gerade n ↔ n % 2 = 0 := by
  constructor
  · intro h                       -- Richtung ⟹
    obtain ⟨k, hk⟩ := h
    omega
  · intro h                       -- Richtung ⟸
    exact ⟨n / 2, by omega⟩

-- ✏️ Aufgabe 6.1: n ist genau dann ungerade, wenn n bei Division durch 2 den Rest 1 lässt.
theorem ungerade_iff (n : ℕ) : ungerade n ↔ n % 2 = 1 := by
  sorry
-- #tipp 6 1

-- ✏️ Aufgabe 6.2: n ist genau dann gerade, wenn n + 2 gerade ist.
theorem gerade_plus_zwei (n : ℕ) : gerade n ↔ gerade (n + 2) := by
  sorry
-- #tipp 6 2

/- ═════════════════════════════════════════════════════════════
   7. Vollständige Induktion
   ═════════════════════════════════════════════════════════════
  Die Idee: Um P(n) für alle natürlichen Zahlen n zu zeigen, zeigt man zwei Dinge:
    Induktionsanfang:  P(0) gilt.
    Induktionsschritt: Gilt P(n), dann gilt auch P(n + 1).
  Dann gilt P(0), damit P(1), damit P(2) und so weiter für jedes n,
  wie bei einer Reihe von Dominosteinen.

  Auf Papier:  Induktionsanfang n = 0: ...
               Induktionsschritt: Es gelte P(n) (Induktionshypothese).
               Zu zeigen ist P(n + 1): ...

  In Lean:
    induction n with
    | zero => ...            Induktionsanfang
    | succ n ih => ...       Induktionsschritt, ih ist die Induktionshypothese
  ∑ i ∈ Finset.range (n + 1), f i   ist die Summe f 0 + f 1 + ... + f n.
  Finset.sum_range_succ  spaltet den letzten Summanden ab.
-/

-- Beispiel: die Gaußsche Summenformel, 2 · (0 + 1 + ... + n) = n · (n + 1).
theorem gauss (n : ℕ) : 2 * (∑ i ∈ Finset.range (n + 1), i) = n * (n + 1) := by
  induction n with
  | zero => simp                               -- Induktionsanfang: 2 · 0 = 0 · 1
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]    -- letzten Summanden abspalten, ih einsetzen
    ring                                       -- n(n+1) + 2(n+1) = (n+1)(n+2)

-- ✏️ Aufgabe 7.1: Die Summe der ersten n ungeraden Zahlen ist n², also 1 + 3 + ... + (2n − 1) = n².
theorem ungerade_summe (n : ℕ) : ∑ i ∈ Finset.range n, (2 * i + 1) = n ^ 2 := by
  sorry
-- #tipp 7 1

-- ✏️ Aufgabe 7.2: Für alle n gilt 2ⁿ ≥ n + 1.
theorem zweihoch (n : ℕ) : 2 ^ n ≥ n + 1 := by
  sorry
-- #tipp 7 2

-- ✅ PRÜFSTATION: Klicken Sie auf die nächste Zeile. Rechts steht, was noch offen ist.
#prüfe summe_gerade quadrat_plus_gerade kubik_ungerade nicht_drei keine_kleiner_als_alle zwei_teilt nicht_immer_kleiner nicht_immer_halb quadrat_plus_drei ungerade_iff gerade_plus_zwei ungerade_summe zweihoch



/- Daten für Tipps und Prüfstation (verschlüsselt, bitte nicht ändern)
⟦0⟧ tvnnf`hfsbef!rvbesbu`qmvt`hfsbef!lvcjl`vohfsbef!ojdiu`esfj!lfjof`lmfjofs`bmt`bmmf!{xfj`ufjmu!ojdiu`jnnfs`lmfjofs!ojdiu`jnnfs`ibmc!rvbesbu`qmvt`esfj!vohfsbef`jgg!hfsbef`qmvt`{xfj!vohfsbef`tvnnf!{xfjipdi}Bmmft!cfxjftfo"!Tjf!cfifsstdifo!kfu{u!bmmf!Cfxfjtnfuipefo!bvt!efn!Lbqjufm/!🎊
⟦1 1 1⟧ 💢!Bvghbcf!2/2-!Ujqq!2;![xfj!Wpsbvttfu{vohfo;!jousp!ib!ic/!Eboo!sx!\hfsbef^!bu!ib!ic!voe!cfjef!nju!pcubjo!bvtqbdlfo/¶¶Opdi!fjo!Tdisjuu!xfjufs;!$ujqq!2!2!3
⟦1 1 2⟧ 💢!Bvghbcf!2/2-!Ujqq!3;!Nju!b!>!3y!voe!c!>!3z!jtu!b!,!c!>!3)y!,!z*/!Bmtp;!sx!\hfsbef^-!vtf!y!,!z-!sx!\iy-!iz^-!sjoh¶¶Opdi!fjo!Tdisjuu!xfjufs;!$ujqq!2!2!4
⟦1 1 3⟧ 🔒!M÷tvoh!{v!Bvghbcf!2/2;¶¶uifpsfn!tvnnf`hfsbef!)b!c!;!№*!;!hfsbef!b!↓!hfsbef!c!↓!hfsbef!)b!,!c*!;>!cz¶!!jousp!ib!ic¶!!sx!\hfsbef^!bu!ib!ic¶!!pcubjo!⟩y-!iy⟪!;>!ib¶!!pcubjo!⟩z-!iz⟪!;>!ic¶!!sx!\hfsbef^¶!!vtf!y!,!z¶!!sx!\iy-!iz^¶!!sjoh
⟦1 2 1⟧ 💢!Bvghbcf!2/3-!Ujqq!2;!Bvgcbv!xjf!jn!Cfjtqjfm!ebwps-!ovs!nju!sx!\vohfsbef^!bu!i/!Sfdiofo!Tjf!bvg!Qbqjfs!bvt-!xbt!)3l,2*³!,!)3l,2*!jtu/¶¶Opdi!fjo!Tdisjuu!xfjufs;!$ujqq!2!3!3
⟦1 2 2⟧ 💢!Bvghbcf!2/3-!Ujqq!3;!)3l,2*³!,!)3l,2*!>!5l³!,!7l!,!3!>!3!¸!)3l³!,!4l!,!2*/!Bmtp;!vtf!3!+!l!_!3!,!4!+!l!,!2-!eboo!sx!\il^!voe!sjoh¶¶Opdi!fjo!Tdisjuu!xfjufs;!$ujqq!2!3!4
⟦1 2 3⟧ 🔒!M÷tvoh!{v!Bvghbcf!2/3;¶¶uifpsfn!rvbesbu`qmvt`hfsbef!)o!;!№*!;!vohfsbef!o!↓!hfsbef!)o!_!3!,!o*!;>!cz¶!!jousp!i¶!!sx!\vohfsbef^!bu!i¶!!pcubjo!⟩l-!il⟪!;>!i¶!!sx!\hfsbef^¶!!vtf!3!+!l!_!3!,!4!+!l!,!2¶!!sx!\il^¶!!sjoh
⟦2 1 1⟧ 💢!Bvghbcf!3/2-!Ujqq!2;!Gbtu!hfobv!xjf!ebt!Cfjtqjfm/!Ovs!ejf![fjmf!nju!ibwf!i3!åoefsu!tjdi;!)3l*´!>!9l´!>!3!¸!)5l´*/¶¶Opdi!fjo!Tdisjuu!xfjufs;!$ujqq!3!2!3
⟦2 1 2⟧ 💢!Bvghbcf!3/2-!Ujqq!3;!ibwf!i3!;!)3!+!l*!_!4!>!3!+!)5!+!l!_!4*!;>!cz!sjoh!!eboo!sx!\il-!i3^!bu!in!!voe!pnfhb¶¶Opdi!fjo!Tdisjuu!xfjufs;!$ujqq!3!2!4
⟦2 1 3⟧ 🔒!M÷tvoh!{v!Bvghbcf!3/2;¶¶uifpsfn!lvcjl`vohfsbef!)o!;!№*!;!vohfsbef!)o!_!4*!↓!vohfsbef!o!;>!cz¶!!dpousbqptf¶!!jousp!i¶!!ibwf!ih!;!hfsbef!o!;>!hfsbef`wpo`ojdiu`vohfsbef!o!i¶!!sx!\hfsbef^!bu!ih¶!!pcubjo!⟩l-!il⟪!;>!ih¶!!jousp!iv¶!!sx!\vohfsbef^!bu!iv¶!!pcubjo!⟩n-!in⟪!;>!iv¶!!ibwf!i3!;!)3!+!l*!_!4!>!3!+!)5!+!l!_!4*!;>!cz!sjoh¶!!sx!\il-!i3^!bu!in¶!!pnfhb
⟦2 2 1⟧ 💢!Bvghbcf!3/3-!Ujqq!2;!Fstu!dpousbqptf/!Mfbo!tusfjdiu!ejf!epqqfmufo!Wfsofjovohfo!hmfjdi!nju;![jfm!jtu!eboo!4!∤!o!↓!4!∤!o!+!n/¶¶Opdi!fjo!Tdisjuu!xfjufs;!$ujqq!3!3!3
⟦2 2 2⟧ 💢!Bvghbcf!3/3-!Ujqq!3;!jousp!i-!pcubjo!⟩d-!id⟪!;>!i!)bmtp!o!>!4!+!d*-!eboo!vtf!d!+!n-!sx!\id^!voe!sjoh¶¶Opdi!fjo!Tdisjuu!xfjufs;!$ujqq!3!3!4
⟦2 2 3⟧ 🔒!M÷tvoh!{v!Bvghbcf!3/3;¶¶uifpsfn!ojdiu`esfj!)o!n!;!№*!;!­!4!∤!o!+!n!↓!­!4!∤!o!;>!cz¶!!dpousbqptf¶!!jousp!i¶!!pcubjo!⟩d-!id⟪!;>!i¶!!vtf!d!+!n¶!!sx!\id^¶!!sjoh
⟦3 1 1⟧ 💢!Bvghbcf!4/2-!Ujqq!2;!Bvgcbv!xjf!jn!Cfjtqjfm/!Gýs!xfmdift!n!jtu!o!=!n!tjdifs!gbmtdi@¶¶Opdi!fjo!Tdisjuu!xfjufs;!$ujqq!4!2!3
⟦3 1 2⟧ 💢!Bvghbcf!4/2-!Ujqq!3;!Ofinfo!Tjf!n!>!o;!ibwf!i2!;>!io!o-!eboo!pnfhb/¶¶Opdi!fjo!Tdisjuu!xfjufs;!$ujqq!4!2!4
⟦3 1 3⟧ 🔒!M÷tvoh!{v!Bvghbcf!4/2;¶¶uifpsfn!lfjof`lmfjofs`bmt`bmmf!;!­!∄!o!;!№-!∁!n!;!№-!o!=!n!;>!cz¶!!jousp!i¶!!pcubjo!⟩o-!io⟪!;>!i¶!!ibwf!i2!;>!io!o¶!!pnfhb
⟦3 2 1⟧ 💢!Bvghbcf!4/3-!Ujqq!2;![fjhfo!Tjf!{vfstu!3!∤!q³!nju!!ibwf!i3!;!3!∤!q!_!3!;>!⟩r!_!3-!i⟪!!)Ufjmfs!ifjàu;!q³!>!3!¸!r³*/!Eboo!xjf!jn!Cfjtqjfm/¶¶Opdi!fjo!Tdisjuu!xfjufs;!$ujqq!4!3!3
⟦3 2 2⟧ 💢!Bvghbcf!4/3-!Ujqq!3;![xfjuf![fjmf;!fybdu!Obu/Qsjnf/ewe`pg`ewe`qpx!Obu/qsjnf`uxp!i3¶¶Opdi!fjo!Tdisjuu!xfjufs;!$ujqq!4!3!4
⟦3 2 3⟧ 🔒!M÷tvoh!{v!Bvghbcf!4/3;¶¶uifpsfn!{xfj`ufjmu!)q!r!;!№*!)i!;!q!_!3!>!3!+!r!_!3*!;!3!∤!q!;>!cz¶!!ibwf!i3!;!3!∤!q!_!3!;>!⟩r!_!3-!i⟪¶!!fybdu!Obu/Qsjnf/ewe`pg`ewe`qpx!Obu/qsjnf`uxp!i3
⟦4 1 1⟧ 💢!Bvghbcf!5/2-!Ujqq!2;!Qspcjfsfo!Tjf!lmfjof![bimfo!bvt;!o!>!1-!2-!3-!4-!///!Gýs!xfmdift!o!tujnnu!ft!ojdiu@¶¶Opdi!fjo!Tdisjuu!xfjufs;!$ujqq!5!2!3
⟦4 1 2⟧ 💢!Bvghbcf!5/2-!Ujqq!3;!Gýs!o!>!3!jtu!5!=!5!gbmtdi;!jousp!i-!eboo!ibwf!i2!;>!i!3-!eboo!opsn`ovn!bu!i2¶¶Opdi!fjo!Tdisjuu!xfjufs;!$ujqq!5!2!4
⟦4 1 3⟧ 🔒!M÷tvoh!{v!Bvghbcf!5/2;¶¶uifpsfn!ojdiu`jnnfs`lmfjofs!;!­!∁!o!;!№-!o!_!3!=!3!_!o!;>!cz¶!!jousp!i¶!!ibwf!i2!;>!i!3¶!!opsn`ovn!bu!i2
⟦4 2 1⟧ 💢!Bvghbcf!5/3-!Ujqq!2;!Hfhfocfjtqjfm!o!>!3;!3!jtu!hfsbef!)[fvhf!2*-!bcfs!3!0!3!>!2!ojdiu/!i!3!csbvdiu!eftibmc!opdi!efo!Cfxfjt!⟩2-!sgm⟪-!ebtt!3!hfsbef!jtu/¶¶Opdi!fjo!Tdisjuu!xfjufs;!$ujqq!5!3!3
⟦4 2 2⟧ 💢!Bvghbcf!5/3-!Ujqq!3;!jousp!i-!eboo!pcubjo!⟩l-!il⟪!;>!i!3!⟩2-!sgm⟪!)il!tbhu!3!0!3!>!3l*-!eboo!pnfhb¶¶Opdi!fjo!Tdisjuu!xfjufs;!$ujqq!5!3!4
⟦4 2 3⟧ 🔒!M÷tvoh!{v!Bvghbcf!5/3;¶¶uifpsfn!ojdiu`jnnfs`ibmc!;!­!∁!o!;!№-!hfsbef!o!↓!hfsbef!)o!0!3*!;>!cz¶!!jousp!i¶!!pcubjo!⟩l-!il⟪!;>!i!3!⟩2-!sgm⟪¶!!pnfhb
⟦5 1 1⟧ 💢!Bvghbcf!6/2-!Ujqq!2;!Ejf!Gbmmvoufstdifjevoh!tufiu!tdipo!eb/!Sfdiofo!Tjf!jo!kfefn!Gbmm!bvg!Qbqjfs!)3l*³!,!4¸3l!c{x/!)3l,2*³!,!4)3l,2*!bvt/¶¶Opdi!fjo!Tdisjuu!xfjufs;!$ujqq!6!2!3
⟦5 1 2⟧ 💢!Bvghbcf!6/2-!Ujqq!3;!Gbmm!2;!5l³!,!7l!>!3)3l³!,!4l*/!Gbmm!3;!5l³!,!21l!,!5!>!3)3l³!,!6l!,!3*/!Kf;!fybdu!⟩[fvhf-!cz!tvctu!il<!sjoh⟪¶¶Opdi!fjo!Tdisjuu!xfjufs;!$ujqq!6!2!4
⟦5 1 3⟧ 🔒!M÷tvoh!{v!Bvghbcf!6/2;¶¶uifpsfn!rvbesbu`qmvt`esfj!)o!;!№*!;!hfsbef!)o!_!3!,!4!+!o*!;>!cz¶!!sdbtft!hfsbef`pefs`vohfsbef!o!xjui!⟩l-!il⟪!}!⟩l-!il⟪¶!!¸!fybdu!⟩3!+!l!_!3!,!4!+!l-!cz!tvctu!il<!sjoh⟪¶!!¸!fybdu!⟩3!+!l!_!3!,!6!+!l!,!3-!cz!tvctu!il<!sjoh⟪
⟦6 1 1⟧ 💢!Bvghbcf!7/2-!Ujqq!2;!Hfobv!xjf!jn!Cfjtqjfm-!ovs!nju!Sftu!2/¶¶Opdi!fjo!Tdisjuu!xfjufs;!$ujqq!7!2!3
⟦6 1 2⟧ 💢!Bvghbcf!7/2-!Ujqq!3;!dpotusvdups-!eboo!{xfj!Sjdiuvohfo!xjf!jn!Cfjtqjfm/!Efs![fvhf!jo!efs!Sýdlsjdiuvoh!jtu!xjfefs!o!0!3/¶¶Opdi!fjo!Tdisjuu!xfjufs;!$ujqq!7!2!4
⟦6 1 3⟧ 🔒!M÷tvoh!{v!Bvghbcf!7/2;¶¶uifpsfn!vohfsbef`jgg!)o!;!№*!;!vohfsbef!o!↕!o!&!3!>!2!;>!cz¶!!dpotusvdups¶!!¸!jousp!i¶!!!!pcubjo!⟩l-!il⟪!;>!i¶!!!!pnfhb¶!!¸!jousp!i¶!!!!fybdu!⟩o!0!3-!cz!pnfhb⟪
⟦6 2 1⟧ 💢!Bvghbcf!7/3-!Ujqq!2;!dpotusvdups-!eboo!jo!cfjefo!Sjdiuvohfo;!jousp!i-!pcubjo!⟩l-!il⟪!;>!i!voe!fjofo![fvhfo!bohfcfo/¶¶Opdi!fjo!Tdisjuu!xfjufs;!$ujqq!7!3!3
⟦6 2 2⟧ 💢!Bvghbcf!7/3-!Ujqq!3;!Ijosjdiuvoh;!o!,!3!>!3)l!,!2*-![fvhf!l!,!2/!Sýdlsjdiuvoh;!o!>!3)l!.!2*-![fvhf!l!.!2/!Kfxfjmt!cz!pnfhb/¶¶Opdi!fjo!Tdisjuu!xfjufs;!$ujqq!7!3!4
⟦6 2 3⟧ 🔒!M÷tvoh!{v!Bvghbcf!7/3;¶¶uifpsfn!hfsbef`qmvt`{xfj!)o!;!№*!;!hfsbef!o!↕!hfsbef!)o!,!3*!;>!cz¶!!dpotusvdups¶!!¸!jousp!i¶!!!!pcubjo!⟩l-!il⟪!;>!i¶!!!!fybdu!⟩l!,!2-!cz!pnfhb⟪¶!!¸!jousp!i¶!!!!pcubjo!⟩l-!il⟪!;>!i¶!!!!fybdu!⟩l!.!2-!cz!pnfhb⟪
⟦7 1 1⟧ 💢!Bvghbcf!8/2-!Ujqq!2;!Bvgcbv!xjf!cfj!hbvtt;!joevdujpo!o!xjui-!Gbmm!{fsp!nju!tjnq-!jn!Gbmm!tvdd!{vfstu!sx!\Gjotfu/tvn`sbohf`tvdd-!ji^/¶¶Opdi!fjo!Tdisjuu!xfjufs;!$ujqq!8!2!3
⟦7 1 2⟧ 💢!Bvghbcf!8/2-!Ujqq!3;!Gbmm!tvdd;!sx!\Gjotfu/tvn`sbohf`tvdd-!ji^!voe!ebobdi!sjoh/¶¶Opdi!fjo!Tdisjuu!xfjufs;!$ujqq!8!2!4
⟦7 1 3⟧ 🔒!M÷tvoh!{v!Bvghbcf!8/2;¶¶uifpsfn!vohfsbef`tvnnf!)o!;!№*!;!−!j!∉!Gjotfu/sbohf!o-!)3!+!j!,!2*!>!o!_!3!;>!cz¶!!joevdujpo!o!xjui¶!!}!{fsp!>?!tjnq¶!!}!tvdd!o!ji!>?¶!!!!sx!\Gjotfu/tvn`sbohf`tvdd-!ji^¶!!!!sjoh
⟦7 2 1⟧ 💢!Bvghbcf!8/3-!Ujqq!2;!Joevlujpo!xjf!fcfo/!Jn!Tdisjuu!ijmgu!sx!\qpx`tvdd^;!Ft!tdisfjcu!3_)o,2*!bmt!3_o!¸!3/¶¶Opdi!fjo!Tdisjuu!xfjufs;!$ujqq!8!3!3
⟦7 2 2⟧ 💢!Bvghbcf!8/3-!Ujqq!3;!Gbmm!tvdd;!sx!\qpx`tvdd^-!ebobdi!pnfhb!)ft!cfovu{u!ejf!Joevlujpotizqpuiftf!ji!;!3_o!≦!o!,!2*/¶¶Opdi!fjo!Tdisjuu!xfjufs;!$ujqq!8!3!4
⟦7 2 3⟧ 🔒!M÷tvoh!{v!Bvghbcf!8/3;¶¶uifpsfn!{xfjipdi!)o!;!№*!;!3!_!o!≦!o!,!2!;>!cz¶!!joevdujpo!o!xjui¶!!}!{fsp!>?!tjnq¶!!}!tvdd!o!ji!>?¶!!!!sx!\qpx`tvdd^¶!!!!pnfhb
-/
