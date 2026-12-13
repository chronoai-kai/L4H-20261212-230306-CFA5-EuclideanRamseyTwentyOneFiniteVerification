import NatCertificate

private theorem witnessPoints :
    intSortedPoints (37 * maximumGapScale : ℕ) 21
      (59 * (maximumGapScale / 10) : ℕ) 2754711960 =
      [0, 5819814000, 25684779120, 25684779120, 27624717120, 30457026600, 32086574520, 40389509160, 46403316960, 49662412800, 54745050360, 55288233000, 56335799520, 57422164800, 63241978800, 65414709360, 68557408920, 69643774200, 71273322120, 73523650200, 82912950120] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 37 59 2754711960 = 19864965120 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 37 59 0 19864965120 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 37 59 1 19864965120 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 37 59 2 19864965120 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 37 59 3 19864965120 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 37 59 4 19864965120 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 37 59 5 19864965120 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 37 59 6 19864965120 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 37 59 7 19864965120 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 37 59 8 19864965120 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 37 59 9 19864965120 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 37 59 10 19864965120 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 37 59 11 19864965120 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 37 59 12 19864965120 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 37 59 13 19864965120 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 37 59 14 19864965120 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 37 59 15 19864965120 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 37 59 16 19864965120 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 37 59 17 19864965120 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 37 59 18 19864965120 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 37 59 19 19864965120 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 37 59 20 19864965120 = true := by
  decide +kernel

theorem exactSample_37_59 :
    ramseyMaxGap ((37 : ℕ) : ℝ) 21 (((59 : ℕ) : ℝ)/10) =
      ((19864965120 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 37 59 (by decide) 19864965120 2754711960 ?_ witnessGap
  intro column
  fin_cases column
  · exact cover_0
  · exact cover_1
  · exact cover_2
  · exact cover_3
  · exact cover_4
  · exact cover_5
  · exact cover_6
  · exact cover_7
  · exact cover_8
  · exact cover_9
  · exact cover_10
  · exact cover_11
  · exact cover_12
  · exact cover_13
  · exact cover_14
  · exact cover_15
  · exact cover_16
  · exact cover_17
  · exact cover_18
  · exact cover_19
  · exact cover_20
