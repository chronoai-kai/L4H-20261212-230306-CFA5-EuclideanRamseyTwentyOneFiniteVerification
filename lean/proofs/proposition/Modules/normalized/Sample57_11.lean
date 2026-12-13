import NatCertificate

private theorem witnessPoints :
    intSortedPoints (57 * maximumGapScale : ℕ) 21
      (11 * (maximumGapScale / 10) : ℕ) 76232716560 =
      [0, 4354590240, 5340535200, 13638905280, 15610795200, 22402860480, 23142319200, 35329694400, 35822666880, 43135092000, 43381578240, 45819053280, 52172920800, 53898324480, 53898324480, 85585500000, 87064417440, 102675212640, 104893588800, 113876642880, 115109074080] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 57 11 76232716560 = 31687175520 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 57 11 0 31687175520 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 57 11 1 31687175520 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 57 11 2 31687175520 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 57 11 3 31687175520 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 57 11 4 31687175520 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 57 11 5 31687175520 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 57 11 6 31687175520 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 57 11 7 31687175520 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 57 11 8 31687175520 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 57 11 9 31687175520 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 57 11 10 31687175520 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 57 11 11 31687175520 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 57 11 12 31687175520 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 57 11 13 31687175520 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 57 11 14 31687175520 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 57 11 15 31687175520 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 57 11 16 31687175520 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 57 11 17 31687175520 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 57 11 18 31687175520 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 57 11 19 31687175520 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 57 11 20 31687175520 = true := by
  decide +kernel

theorem exactSample_57_11 :
    ramseyMaxGap ((57 : ℕ) : ℝ) 21 (((11 : ℕ) : ℝ)/10) =
      ((31687175520 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 57 11 (by decide) 31687175520 76232716560 ?_ witnessGap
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
