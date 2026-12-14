import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 491450960 (.node 330810480 (.node 284524240 (.node 232792560 (.leaf 148140720) .empty) (.leaf 299304720)) (.node 432329040 (.leaf 387987600) (.leaf 465585120))) (.node 994659120 (.node 785674890 (.node 581981400 (.leaf 534053520) .empty) (.leaf 989368380)) (.node 1020705840 (.leaf 1008767760) (.leaf 1130706720))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 37 3 18623404800) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 1888206320 (.node 1696060080 (.node 1629547920 (.node 1563035760 (.leaf 1378848240) .empty) (.leaf 1681279600)) (.node 1829084400 (.leaf 1784742960) (.leaf 1862340480))) (.node 2386123740 (.node 1978736760 (.leaf 1930808880) (.leaf 2182430250)) (.node 2417461200 (.leaf 2391414480) (.leaf 2527462080))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 37 3 18623404800) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 1163962800 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 37 3 18623404800) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 3259095840 (.node 3092815440 (.node 2959791120 (.node 2871108240 (.leaf 2775603600) .empty) (.leaf 3078034960)) (.node 3225839760 (.leaf 3181498320) (.leaf 3237932880))) (.node 3467383920 (.node 3327564240 (.leaf 3284961680) (.leaf 3375492120)) (.node 3776412640 (.leaf 3579185610) (.leaf 3782879100))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 37 3 18623404800) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 4578253680 (.node 4267863600 (.node 4172358960 (.node 3957473520 (.leaf 3814216560) .empty) (.leaf 4203959760)) (.node 4474790320 (.leaf 4356546480) (.leaf 4489570800))) (.node 4772247480 (.node 4634688240 (.leaf 4622595120) (.leaf 4655851200)) (.node 4888643760 (.leaf 4864139280) (.leaf 4966241280))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 37 3 18623404800) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 3788169840 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 37 3 18623404800) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 2560718160 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 37 3 18623404800) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 5753301840 (.node 5354228880 (.node 5184925200 (.node 5179634460 (.leaf 5173168000) .empty) (.leaf 5210971920)) (.node 5600715120 (.leaf 5509423920) (.leaf 5664618960))) (.node 6031443600 (.node 5975009040 (.node 5886326160 (.leaf 5871545680) .empty) (.leaf 6019350480)) (.node 6169002840 (.leaf 6052606560) (.leaf 6285399120))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 37 3 18623404800) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 7150057200 (.node 6750984240 (.node 6581680560 (.node 6569923360 (.leaf 6451679520) .empty) (.leaf 6607727280)) (.node 6997470480 (.leaf 6906179280) (.leaf 7061374320))) (.node 7416105840 (.node 7283081520 (.leaf 7268301040) (.leaf 7371764400)) (.node 7449361920 (.leaf 7428198960) (.leaf 7565758200))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 37 3 18623404800) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 6362996640 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 37 3 18623404800) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 8394225840 (.node 8000712720 (.node 7848434880 (.node 7759752000 (.leaf 7682154480) .empty) (.leaf 7978435920)) (.node 8147739600 (.leaf 8004482640) (.leaf 8302934640))) (.node 8665056400 (.node 8546812560 (.leaf 8458129680) (.leaf 8561593040)) (.node 8768519760 (.leaf 8679836880) (.leaf 8824954320))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 37 3 18623404800) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 9544494960 (.node 9245190240 (.node 9078909840 (.node 9043095600 (.leaf 8962513560) .empty) (.leaf 9156507360)) (.node 9397468080 (.leaf 9270621360) (.leaf 9401238000))) (.node 9951881940 (.node 9854885040 (.leaf 9699690000) (.leaf 9943567920)) (.node 10010080080 (.leaf 9958348400) (.leaf 10061811760))))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 37 3 18623404800) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 8846117280 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 37 3 18623404800) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 7646340240 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 37 3 18623404800) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 4975940970 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 37 3 18623404800) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 10667376720 (.node 10439850960 (.node 10242872640 (.node 10221709680 (.leaf 10165275120) .empty) (.leaf 10359268920)) (.node 10553262720 (.leaf 10475665200) (.leaf 10641945600))) (.node 11251640400 (.node 11068228080 (.node 10941250320 (.leaf 10797993360) .empty) (.leaf 11096445360)) (.node 11348637300 (.leaf 11340323280) (.leaf 11355103760))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 37 3 18623404800) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 12064132080 (.node 11836606320 (.node 11618465040 (.node 11552330790 (.leaf 11458567120) .empty) (.leaf 11756024280)) (.node 11950018080 (.leaf 11872420560) (.leaf 12038700960))) (.node 12534041520 (.node 12464983440 (.leaf 12338005680) (.leaf 12493200720)) (.node 12648395760 (.leaf 12604054320) (.leaf 12737078640))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 37 3 18623404800) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 11406835440 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 37 3 18623404800) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 13435456320 (.node 13152779640 (.node 12949086150 (.node 12855322480 (.leaf 12803590800) .empty) (.leaf 13015220400)) (.node 13269175920 (.leaf 13233361680) (.leaf 13346773440))) (.node 13861738800 (.node 13501968480 (.leaf 13460887440) (.leaf 13734761040)) (.node 13930796880 (.leaf 13867785360) (.leaf 14000809680))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 37 3 18623404800) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 14630117040 (.node 14337282960 (.node 14200346160 (.node 14142148020 (.leaf 14133834000) .empty) (.leaf 14271974640)) (.node 14411975760 (.leaf 14345841510) (.leaf 14549535000))) (.node 14898723840 (.node 14743528800 (.leaf 14665931280) (.leaf 14832211680)) (.node 15264540720 (.leaf 15258494160) (.leaf 15397565040))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 37 3 18623404800) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 14045151120 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 37 3 18623404800) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 12745392660 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 37 3 18623404800) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 16026872400 (.node 15734038320 (.node 15597101520 (.node 15538903380 (.leaf 15530589360) .empty) (.leaf 15668730000)) (.node 15808731120 (.leaf 15742596870) (.leaf 15946290360))) (.node 16295479200 (.node 16140284160 (.leaf 16062686640) (.leaf 16179082920)) (.node 16528271760 (.leaf 16334277960) (.leaf 16631735120))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 37 3 18623404800) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 17130793680 (.node 16935658740 (.node 16838661840 (.node 16794320400 (.leaf 16661296080) .empty) (.leaf 16927344720)) (.node 17065485360 (.leaf 16993856880) (.leaf 17067370320))) (.node 17537039520 (.node 17423627760 (.leaf 17343045720) (.leaf 17459442000)) (.node 17731033320 (.leaf 17692234560) (.leaf 17925027120))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 37 3 18623404800) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 16655249520 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 37 3 18623404800) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 18462240720 (.node 18235417200 (.node 18131953840 (.node 18058051440 (.leaf 18052004880) .empty) (.leaf 18191075760)) (.node 18332414100 (.leaf 18324100080) (.leaf 18390612240))) (.node 18756429120 (.node 18527549040 (.leaf 18464125680) (.leaf 18739801080)) (.node 18898523280 (.leaf 18856197360) (.leaf 18933794880))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 37 3 18623404800) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 19632172560 (.node 19448760240 (.node 19403944560 (.node 19321782480 (.leaf 19127788680) .empty) (.leaf 19425245840)) (.node 19528709200 (.leaf 19454806800) (.leaf 19587831120))) (.node 19858996080 (.node 19729169460 (.leaf 19720855440) (.leaf 19787367600)) (.node 20295278640 (.leaf 20153184480) (.leaf 20330550240))))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 37 3 18623404800) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 19088989920 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 37 3 18623404800) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 18028490480 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 37 3 18623404800) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 15441906480 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 37 3 18623404800) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 10155575430 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 37 3 18623404800) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 20925464560 (.node 20845515600 (.node 20800699920 (.node 20718537840 (.leaf 20524544040) .empty) (.leaf 20822001200)) (.node 20897609040 (.leaf 20851562160) (.leaf 20922231330))) (.node 21255751440 (.node 21125924820 (.node 21028927920 (.leaf 20984586480) .empty) (.leaf 21184122960)) (.node 21600699120 (.leaf 21549939840) (.leaf 21692034000))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 37 3 18623404800) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 22318986690 (.node 22218756560 (.node 22115293200 (.node 21921299400 (.leaf 21882500640) .empty) (.leaf 22197455280)) (.node 22248317520 (.leaf 22242270960) (.leaf 22294364400))) (.node 22652506800 (.node 22522680180 (.leaf 22425683280) (.leaf 22580878320)) (.node 22917134240 (.leaf 22736073360) (.leaf 22946695200))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 37 3 18623404800) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 21727305600 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 37 3 18623404800) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 23645072880 (.node 23512048560 (.node 23279256000 (.node 23124060960 (.leaf 23088789360) .empty) (.leaf 23318054760)) (.node 23615511920 (.leaf 23594210640) (.leaf 23639026320))) (.node 23919435540 (.node 23715742050 (.leaf 23691119760) (.leaf 23822438640)) (.node 24049262160 (.leaf 23977633680) (.leaf 24132828720))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 37 3 18623404800) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 25012267280 (.node 24676011360 (.node 24485544720 (.node 24470606160 (.leaf 24343450560) .empty) (.leaf 24520816320)) (.node 24792407640 (.leaf 24714810120) (.leaf 24908803920))) (.node 25219194000 (.node 25087875120 (.leaf 25041828240) (.leaf 25112497410)) (.node 25374389040 (.leaf 25316190900) (.leaf 25529584080))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 37 3 18623404800) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 24313889600 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 37 3 18623404800) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 22997454480 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 37 3 18623404800) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 26305559280 (.node 26111565480 (.node 25882300080 (.node 25867361520 (.leaf 25740205920) .empty) (.leaf 26072766720)) (.node 26172534960 (.leaf 26134027920) (.leaf 26202095920))) (.node 26615949360 (.node 26484630480 (.node 26438583600 (.leaf 26409022640) .empty) (.leaf 26509252770)) (.node 26728818480 (.leaf 26712946260) (.leaf 26771144400))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 37 3 18623404800) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 27569290320 (.node 27469522080 (.node 27264116880 (.node 27236729520 (.leaf 27136961280) .empty) (.leaf 27279055440)) (.node 27523243440 (.leaf 27508320840) (.leaf 27530783280))) (.node 27835338960 (.node 27702314640 (.leaf 27598851280) (.leaf 27805778000)) (.node 28125573840 (.leaf 27881385840) (.leaf 28167899760))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 37 3 18623404800) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 26926339440 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 37 3 18623404800) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 58216047120 (.node 28919998800 (.node 28660872240 (.node 28633484880 (.leaf 28478289840) .empty) (.leaf 28675810800)) (.node 28995606640 (.leaf 28966045680) (.leaf 29099070000))) (.node 58600236240 (.node 58464188640 (.leaf 58430932560) (.leaf 58586127600)) (.node 58809220470 (.leaf 58605526980) (.leaf 58896517680))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 37 3 18623404800) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 59362102800 (.node 59206907760 (.node 59129310240 (.node 59103444400 (.leaf 59060841840) .empty) (.leaf 59162566320)) (.node 59264084880 (.leaf 59245706520) (.leaf 59310371120))) (.node 59612802480 (.node 59446754640 (.leaf 59400901560) (.leaf 59594895360)) (.node 59860944000 (.leaf 59827687920) (.leaf 59937237360))))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 37 3 18623404800) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 59012913960 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 37 3 18623404800) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 28323094800 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 37 3 18623404800) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 25710644960 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 37 3 18623404800) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 60651415440 (.node 60500199760 (.node 60293273040 (.node 60002282340 (.leaf 59996991600) .empty) (.leaf 60409669320)) (.node 60559321680 (.leaf 60526065600) (.leaf 60603663120))) (.node 60991650720 (.node 60797656920 (.node 60758858160 (.leaf 60707126480) .empty) (.leaf 60843510000)) (.node 61198577440 (.leaf 61009557840) (.leaf 61224443280))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 37 3 18623404800) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 61922820960 (.node 61690028400 (.node 61393746960 (.node 61379638320 (.leaf 61333992720) .empty) (.leaf 61399037700)) (.node 61823052720 (.leaf 61806424680) (.leaf 61896955120))) (.node 62155613520 (.node 62000418480 (.leaf 61956077040) (.leaf 62048170800)) (.node 62240265360 (.leaf 62194412280) (.leaf 62388406080))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 37 3 18623404800) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 61257699360 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 37 3 18623404800) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 62931588720 (.node 62730748080 (.node 62621198640 (.node 62595332800 (.leaf 62406313200) .empty) (.leaf 62654454720)) (.node 62790502320 (.leaf 62776393680) (.leaf 62795793060))) (.node 63352832400 (.node 63219808080 (.leaf 63086783760) (.leaf 63293710480)) (.node 63444926160 (.leaf 63397173840) (.leaf 63552368880))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 37 3 18623404800) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 64127503440 (.node 63988854930 (.node 63797413680 (.node 63785161440 (.leaf 63637020720) .empty) (.leaf 63803068560)) (.node 64017954000 (.leaf 63992088160) (.leaf 64051210080))) (.node 64483539120 (.node 64192548420 (.leaf 64173149040) (.leaf 64328344080)) (.node 64690465840 (.leaf 64616563440) (.leaf 64749587760))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 37 3 18623404800) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 63591167640 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 37 3 18623404800) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 62400658320 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 37 3 18623404800) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 65589303780 (.node 65033776080 (.node 64987923000 (.node 64949124240 (.leaf 64841681520) .empty) (.leaf 65003898960)) (.node 65385610290 (.leaf 65181916800) (.leaf 65414709360))) (.node 66013318800 (.node 65880294480 (.leaf 65725099440) (.leaf 65983757840)) (.node 66146343120 (.leaf 66087221200) (.leaf 66190684560))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 37 3 18623404800) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 67121854800 (.node 66578672160 (.node 66400654320 (.node 66384678360 (.leaf 66345879600) .empty) (.leaf 66430531440)) (.node 66933987120 (.leaf 66782365650) (.leaf 66986059140))) (.node 67483976560 (.node 67380513200 (.leaf 67277049840) (.leaf 67410074160)) (.node 67587439920 (.leaf 67543098480) (.leaf 67635192240))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 37 3 18623404800) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 66238436880 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 37 3 18623404800) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 68518610160 (.node 67975427520 (.node 67827286800 (.node 67797409680 (.leaf 67781433720) .empty) (.leaf 67859031240)) (.node 68330742480 (.leaf 68179121010) (.leaf 68382814500))) (.node 68880731920 (.node 68777268560 (.leaf 68673805200) (.leaf 68806829520)) (.node 69031947600 (.leaf 68939853840) (.leaf 69139390320))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 37 3 18623404800) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 70277487280 (.node 69779569860 (.node 69372182880 (.node 69224042160 (.leaf 69194165040) .empty) (.leaf 69575876370)) (.node 70070560560 (.leaf 69915365520) (.leaf 70203584880))) (.node 70620797520 (.node 70536145680 (.leaf 70428702960) (.leaf 70574944440)) (.node 71467315920 (.leaf 70768938240) (.leaf 72165693600))))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 37 3 18623404800) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 69178189080 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 37 3 18623404800) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 67742634960 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 37 3 18623404800) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 64793929200 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 37 3 18623404800) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 59982882960 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 37 3 18623404800) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 20485745280 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 37 3 18623404800) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (37 * maximumGapScale : ℕ) 21
      (3 * (maximumGapScale / 10) : ℕ) 29099070000 =
      [0, 0, 9311702400, 9311702400, 20485745280, 20485745280, 25141596480, 25141596480, 26072766720, 26072766720, 44696171520, 44696171520, 56335799520, 56335799520, 58663725120, 58663725120, 67044257280, 67044257280, 69837768000, 78683885280, 78683885280] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 37 3 29099070000 = 18623404800 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 37 3 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 37 3 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 37 3 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 37 3 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 37 3 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 37 3 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 37 3 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 37 3 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 37 3 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 37 3 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 37 3 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 37 3 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 37 3 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 37 3 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 37 3 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 37 3 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 37 3 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 37 3 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 37 3 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 37 3 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 37 3 20 phases = true := by
  decide +kernel

theorem exactSample_37_3 :
    ramseyMaxGap ((37 : ℕ) : ℝ) 21 (((3 : ℕ) : ℝ)/10) =
      ((18623404800 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 37 3 (by decide) 18623404800 29099070000 phases ?_ phasesBound witnessGap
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
