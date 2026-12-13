import NatCertificate

private theorem witnessPoints :
    intSortedPoints (31 * maximumGapScale : ℕ) 21
      (50 * (maximumGapScale / 10) : ℕ) 18856197360 =
      [0, 2793510720, 18623404800, 18623404800, 19321782480, 24908803920, 27003936960, 38177979840, 41669868240, 42135453360, 42368245920, 43997793840, 45161756640, 46092926880, 47722474800, 52611118560, 55171836720, 57034177200, 58430932560, 60060480480, 68208220080] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 31 50 18856197360 = 15829894080 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 31 50 0 15829894080 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 31 50 1 15829894080 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 31 50 2 15829894080 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 31 50 3 15829894080 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 31 50 4 15829894080 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 31 50 5 15829894080 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 31 50 6 15829894080 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 31 50 7 15829894080 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 31 50 8 15829894080 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 31 50 9 15829894080 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 31 50 10 15829894080 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 31 50 11 15829894080 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 31 50 12 15829894080 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 31 50 13 15829894080 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 31 50 14 15829894080 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 31 50 15 15829894080 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 31 50 16 15829894080 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 31 50 17 15829894080 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 31 50 18 15829894080 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 31 50 19 15829894080 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 31 50 20 15829894080 = true := by
  decide +kernel

theorem exactSample_31_50 :
    ramseyMaxGap ((31 : ℕ) : ℝ) 21 (((50 : ℕ) : ℝ)/10) =
      ((15829894080 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 31 50 (by decide) 15829894080 18856197360 ?_ witnessGap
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
