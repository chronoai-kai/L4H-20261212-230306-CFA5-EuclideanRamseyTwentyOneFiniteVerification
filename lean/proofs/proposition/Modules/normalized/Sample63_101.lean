import NatCertificate

private theorem witnessPoints :
    intSortedPoints (63 * maximumGapScale : ℕ) 21
      (101 * (maximumGapScale / 10) : ℕ) 89625135600 =
      [0, 3259095840, 8380532160, 20020160160, 26538351840, 33522128640, 40971490560, 75424789440, 75424789440, 82408566240, 85202076960, 95444949600, 106153407360, 111740428800, 124776812160, 125707982400, 127104737760, 128967078240, 137347610400, 141072291360, 145262557440] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 63 101 89625135600 = 34453298880 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 63 101 0 34453298880 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 63 101 1 34453298880 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 63 101 2 34453298880 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 63 101 3 34453298880 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 63 101 4 34453298880 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 63 101 5 34453298880 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 63 101 6 34453298880 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 63 101 7 34453298880 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 63 101 8 34453298880 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 63 101 9 34453298880 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 63 101 10 34453298880 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 63 101 11 34453298880 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 63 101 12 34453298880 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 63 101 13 34453298880 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 63 101 14 34453298880 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 63 101 15 34453298880 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 63 101 16 34453298880 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 63 101 17 34453298880 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 63 101 18 34453298880 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 63 101 19 34453298880 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 63 101 20 34453298880 = true := by
  decide +kernel

theorem exactSample_63_101 :
    ramseyMaxGap ((63 : ℕ) : ℝ) 21 (((101 : ℕ) : ℝ)/10) =
      ((34453298880 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 63 101 (by decide) 34453298880 89625135600 ?_ witnessGap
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
