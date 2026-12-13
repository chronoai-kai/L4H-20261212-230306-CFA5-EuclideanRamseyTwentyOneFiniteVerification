import NatCertificate

private theorem witnessPoints :
    intSortedPoints (21 * maximumGapScale : ℕ) 21
      (8 * (maximumGapScale / 10) : ℕ) 6052606560 =
      [0, 1396755360, 1396755360, 13036383360, 13036383360, 13967553600, 13967553600, 20951330400, 20951330400, 27935107200, 27935107200, 29331862560, 39109150080, 39109150080, 40971490560, 43299416160, 43299416160, 43765001280, 43765001280, 46558512000, 46558512000] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 21 8 6052606560 = 11639628000 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 21 8 0 11639628000 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 21 8 1 11639628000 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 21 8 2 11639628000 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 21 8 3 11639628000 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 21 8 4 11639628000 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 21 8 5 11639628000 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 21 8 6 11639628000 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 21 8 7 11639628000 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 21 8 8 11639628000 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 21 8 9 11639628000 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 21 8 10 11639628000 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 21 8 11 11639628000 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 21 8 12 11639628000 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 21 8 13 11639628000 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 21 8 14 11639628000 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 21 8 15 11639628000 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 21 8 16 11639628000 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 21 8 17 11639628000 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 21 8 18 11639628000 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 21 8 19 11639628000 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 21 8 20 11639628000 = true := by
  decide +kernel

theorem exactSample_21_8 :
    ramseyMaxGap ((21 : ℕ) : ℝ) 21 (((8 : ℕ) : ℝ)/10) =
      ((11639628000 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 21 8 (by decide) 11639628000 6052606560 ?_ witnessGap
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
