import NatCertificate

private theorem witnessPoints :
    intSortedPoints (12 * maximumGapScale : ℕ) 21
      (29 * (maximumGapScale / 10) : ℕ) 3724680960 =
      [0, 0, 6285399120, 6285399120, 6285399120, 8147739600, 8147739600, 8380532160, 11872420560, 11872420560, 13036383360, 13967553600, 13967553600, 16761064320, 16761064320, 17459442000, 17459442000, 18623404800, 21416915520, 21416915520, 24908803920] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 12 29 3724680960 = 6285399120 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 12 29 0 6285399120 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 12 29 1 6285399120 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 12 29 2 6285399120 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 12 29 3 6285399120 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 12 29 4 6285399120 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 12 29 5 6285399120 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 12 29 6 6285399120 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 12 29 7 6285399120 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 12 29 8 6285399120 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 12 29 9 6285399120 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 12 29 10 6285399120 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 12 29 11 6285399120 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 12 29 12 6285399120 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 12 29 13 6285399120 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 12 29 14 6285399120 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 12 29 15 6285399120 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 12 29 16 6285399120 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 12 29 17 6285399120 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 12 29 18 6285399120 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 12 29 19 6285399120 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 12 29 20 6285399120 = true := by
  decide +kernel

theorem exactSample_12_29 :
    ramseyMaxGap ((12 : ℕ) : ℝ) 21 (((29 : ℕ) : ℝ)/10) =
      ((6285399120 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 12 29 (by decide) 6285399120 3724680960 ?_ witnessGap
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
