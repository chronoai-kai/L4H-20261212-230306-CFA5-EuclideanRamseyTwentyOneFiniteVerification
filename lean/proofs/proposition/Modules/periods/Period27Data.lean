import TableIntervals

def accepted27 : List (ℕ × ℤ) :=
  [(3,13967553600),
  (5,13967553600),
  (40,13967553600),
  (95,13967553600),
  (130,13967553600),
  (132,13967553600)]

def rejected27_0 : List (ℕ × ℤ) :=
  [(0,0),
  (1,58198140000),
  (2,53542288800),
  (4,12803590800),
  (6,16761064320),
  (7,27003936960),
  (8,25607181600),
  (9,2095133040),
  (10,13967553600),
  (11,11639628000),
  (12,32252351040),
  (13,2327925600),
  (14,4190266080),
  (15,3491888400),
  (16,3259095840),
  (17,46558512000),
  (18,0),
  (19,5819814000),
  (20,17548977600),
  (21,27935107200)]

def rejected27_1 : List (ℕ × ℤ) :=
  [(22,2095133040),
  (23,50050400400),
  (24,42664527360),
  (25,9311702400),
  (26,24168100320),
  (27,6285399120),
  (28,18856197360),
  (29,2968105140),
  (30,0),
  (31,38610308880),
  (32,2327925600),
  (33,34918884000),
  (34,14665931280),
  (35,25607181600),
  (36,0),
  (37,41796846000),
  (38,11639628000),
  (39,16062686640),
  (41,7216569360),
  (42,24443218800)]

def rejected27_2 : List (ℕ × ℤ) :=
  [(43,51214363200),
  (44,36315639360),
  (45,10475665200),
  (46,5819814000),
  (47,21649708080),
  (48,18856197360),
  (49,11660790960),
  (50,3200897700),
  (51,45394549200),
  (52,21416915520),
  (53,4655851200),
  (54,0),
  (55,8147739600),
  (56,931170240),
  (57,43299416160),
  (58,3957473520),
  (59,25839974160),
  (60,0),
  (61,21607382160),
  (62,1504198080)]

def rejected27_3 : List (ℕ × ℤ) :=
  [(63,2095133040),
  (64,13036383360),
  (65,40273112880),
  (66,38410772400),
  (67,33754921200),
  (68,60526065600),
  (69,55870214400),
  (70,48420852480),
  (71,11872420560),
  (72,0),
  (73,15704544240),
  (74,9819613440),
  (75,3491888400),
  (76,5587021440),
  (77,465585120),
  (78,39807527760),
  (79,24908803920),
  (80,23279256000),
  (81,6285399120),
  (82,2095133040)]

def rejected27_4 : List (ℕ × ℤ) :=
  [(83,10010080080),
  (84,48886437600),
  (85,28226097900),
  (86,19766204640),
  (87,12570798240),
  (88,9777287520),
  (89,4190266080),
  (90,0),
  (91,37479602160),
  (92,43066623600),
  (93,6983776800),
  (94,24210426240),
  (96,15364308960),
  (97,2095133040),
  (98,40632883200),
  (99,2095133040),
  (100,5819814000),
  (101,16761064320),
  (102,59362102800),
  (103,2560718160)]

def rejected27_5 : List (ℕ × ℤ) :=
  [(104,44430122880),
  (105,3491888400),
  (106,28458890460),
  (107,9777287520),
  (108,0),
  (109,7258895280),
  (110,10475665200),
  (111,46156415760),
  (112,44230586400),
  (113,29331862560),
  (114,3491888400),
  (115,2417461200),
  (116,7914947040),
  (117,2095133040),
  (118,47722474800),
  (119,2560718160),
  (120,0),
  (121,20718537840),
  (122,10941250320),
  (123,49711793040)]

def rejected27_6 : List (ℕ × ℤ) :=
  [(124,19787367600),
  (125,12803590800),
  (126,0),
  (127,5819814000),
  (128,1163962800),
  (129,698377680),
  (131,18623404800),
  (133,40738698000),
  (134,36082846800)]

def rejected27 : List (ℕ × ℤ) := rejected27_0 ++ rejected27_1 ++ rejected27_2 ++ rejected27_3 ++ rejected27_4 ++ rejected27_5 ++ rejected27_6

theorem checked_keys_27 : (accepted27.map Prod.fst).toFinset ∪
    (rejected27.map Prod.fst).toFinset = Finset.range (5*27) := by
  decide +kernel

theorem period_card_27 : (tablePeriodIntervals 27 accepted27).card = 6 := by
  decide +kernel

theorem admissible_27 : ∀ entry ∈ accepted27, tableEntryAdmissible 27 entry := by
  intro entry member
  simp only [accepted27, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals norm_num [tableEntryAdmissible, maximumGapScale]

private theorem rejection_0 : rejectionChecks 27 rejected27_0 = true := by
  decide +kernel

private theorem rejection_1 : rejectionChecks 27 rejected27_1 = true := by
  decide +kernel

private theorem rejection_2 : rejectionChecks 27 rejected27_2 = true := by
  decide +kernel

private theorem rejection_3 : rejectionChecks 27 rejected27_3 = true := by
  decide +kernel

private theorem rejection_4 : rejectionChecks 27 rejected27_4 = true := by
  decide +kernel

private theorem rejection_5 : rejectionChecks 27 rejected27_5 = true := by
  decide +kernel

private theorem rejection_6 : rejectionChecks 27 rejected27_6 = true := by
  decide +kernel

theorem checked_rejections_27 : ∀ entry ∈ rejected27,
    (((27-1)/4 : ℕ) : ℝ) < ramseyMaxGap ((27 : ℕ) : ℝ) 21 ((entry.1 : ℝ)/10) := by
  apply rejected_of_checks 27 (by decide)
  simp only [rejected27, rejectionChecks_append,
    show (rejectionChecks 27 rejected27_0) = true from rejection_0, show (rejectionChecks 27 rejected27_1) = true from rejection_1, show (rejectionChecks 27 rejected27_2) = true from rejection_2, show (rejectionChecks 27 rejected27_3) = true from rejection_3, show (rejectionChecks 27 rejected27_4) = true from rejection_4, show (rejectionChecks 27 rejected27_5) = true from rejection_5, show (rejectionChecks 27 rejected27_6) = true from rejection_6, Bool.and_true]
