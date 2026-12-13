import NatCertificate

private theorem witnessPoints :
    intSortedPoints (15 * maximumGapScale : ℕ) 21
      (2 * (maximumGapScale / 10) : ℕ) 6285399120 =
      [0, 2327925600, 2327925600, 3026303280, 3026303280, 10475665200, 10475665200, 11872420560, 14200346160, 14200346160, 15364308960, 15364308960, 20485745280, 24676011360, 24676011360, 26771144400, 26771144400, 28167899760, 30263032800, 30263032800, 32125373280] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 15 2 6285399120 = 7449361920 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 15 2 0 7449361920 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 15 2 1 7449361920 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 15 2 2 7449361920 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 15 2 3 7449361920 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 15 2 4 7449361920 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 15 2 5 7449361920 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 15 2 6 7449361920 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 15 2 7 7449361920 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 15 2 8 7449361920 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 15 2 9 7449361920 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 15 2 10 7449361920 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 15 2 11 7449361920 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 15 2 12 7449361920 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 15 2 13 7449361920 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 15 2 14 7449361920 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 15 2 15 7449361920 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 15 2 16 7449361920 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 15 2 17 7449361920 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 15 2 18 7449361920 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 15 2 19 7449361920 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 15 2 20 7449361920 = true := by
  decide +kernel

theorem exactSample_15_2 :
    ramseyMaxGap ((15 : ℕ) : ℝ) 21 (((2 : ℕ) : ℝ)/10) =
      ((7449361920 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 15 2 (by decide) 7449361920 6285399120 ?_ witnessGap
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
