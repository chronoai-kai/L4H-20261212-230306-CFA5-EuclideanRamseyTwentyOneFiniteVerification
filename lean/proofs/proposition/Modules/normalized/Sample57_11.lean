import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 989368380 (.node 532097280 (.node 387987600 (.node 232792560 (.leaf 77597520) .empty) (.leaf 494684190)) (.node 862701840 (.leaf 698377680) (.leaf 931170240))) (.node 1396755360 (.node 1296987120 (.leaf 1030938480) (.leaf 1319157840)) (.node 1563035760 (.leaf 1417918320) (.leaf 1629547920))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 57 11 31687175520) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 2444321880 (.node 2310018480 (.node 2061876960 (.leaf 1862340480) (.leaf 2095133040)) (.node 2381646960 (.leaf 2345832720) (.leaf 2417461200))) (.node 3026303280 (.node 2793510720 (.leaf 2638315680) (.leaf 2899325520)) (.node 3237932880 (.leaf 3092815440) (.leaf 3259095840))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 57 11 31687175520) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 1716845130 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 57 11 31687175520) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 4719340080 (.node 4073869800 (.node 3666482820 (.node 3546663120 (.leaf 3491888400) .empty) (.leaf 3957473520)) (.node 4578253680 (.leaf 4423058640) (.leaf 4622595120))) (.node 5509423920 (.node 5199033840 (.leaf 4888643760) (.leaf 5354228880)) (.node 5703417720 (.leaf 5653533600) (.leaf 5819814000))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 57 11 31687175520) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 6838281450 (.node 6518191680 (.node 6418423440 (.leaf 6110804700) (.leaf 6440594160)) (.node 6684472080 (.leaf 6539354640) (.leaf 6750984240))) (.node 7431454800 (.node 7216569360 (.leaf 6983776800) (.leaf 7332965640)) (.node 7503083280 (.leaf 7467269040) (.leaf 7538897520))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 57 11 31687175520) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 5984138160 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 57 11 31687175520) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 3300176880 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 57 11 31687175520) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 8613324720 (.node 8214251760 (.node 8020761840 (.node 7914947040 (.leaf 7759752000) .empty) (.leaf 8147739600)) (.node 8380532160 (.leaf 8359369200) (.leaf 8496928440))) (.node 9195306120 (.node 8787919140 (.leaf 8668099440) (.leaf 9078909840)) (.node 9544494960 (.leaf 9245190240) (.leaf 9699690000))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 57 11 31687175520) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 10824854040 (.node 10276128720 (.node 10010080080 (.leaf 9840776400) (.leaf 10179383760)) (.node 10475665200 (.leaf 10320470160) (.leaf 10774969920))) (.node 11352060720 (.node 11105574480 (.leaf 10941250320) (.leaf 11232241020)) (.node 11639628000 (.leaf 11539859760) (.leaf 11660790960))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 57 11 31687175520) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 9744031440 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 57 11 31687175520) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 12624519600 (.node 12454401960 (.node 11959717770 (.leaf 11872420560) (.leaf 12105213120)) (.node 12552891120 (.leaf 12517076880) (.leaf 12588705360))) (.node 13181878710 (.node 12881188320 (.leaf 12687194520) (.leaf 13036383360)) (.node 13335688080 (.leaf 13269175920) (.leaf 13480805520))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 57 11 31687175520) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 14821126320 (.node 14200346160 (.node 13789535760 (.leaf 13734761040) (.leaf 13909355460)) (.node 14366626560 (.leaf 14316742440) (.leaf 14665931280))) (.node 30495825360 (.node 14962212720 (.leaf 14865467760) (.leaf 15131516400)) (.node 30761874000 (.leaf 30665129040) (.leaf 30806215440))))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 57 11 31687175520) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 13501968480 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 57 11 31687175520) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 11805908400 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 57 11 31687175520) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 7565758200 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 57 11 31687175520) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 32358165840 (.node 32084292240 (.node 31717986300 (.node 31426995600 (.leaf 31310599320) .empty) (.leaf 31892580720)) (.node 32146536240 (.leaf 32125373280) (.leaf 32291653680))) (.node 32940147240 (.node 32823750960 (.leaf 32485143600) (.leaf 32931193680)) (.node 33002822160 (.leaf 32967007920) (.leaf 33038636400))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 57 11 31687175520) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 34087482000 (.node 33754921200 (.node 33522128640 (.leaf 33322592160) (.leaf 33667623990)) (.node 33966550800 (.leaf 33821433360) (.leaf 34065311280))) (.node 34453298880 (.node 34305158160 (.leaf 34162308180) (.leaf 34353530640)) (.node 34686091440 (.leaf 34521767280) (.leaf 34768253520))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 57 11 31687175520) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 33289336080 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 57 11 31687175520) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 35786565360 (.node 35151676560 (.node 34996481520 (.leaf 34889784930) (.leaf 35035280280)) (.node 35384469120 (.leaf 35306871600) (.leaf 35617261680))) (.node 36432035640 (.node 35927651760 (.leaf 35883310320) (.leaf 36082846800)) (.node 36839422620 (.leaf 36548431920) (.leaf 37014017040))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 57 11 31687175520) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 38088444240 (.node 37679138640 (.node 37413090000 (.leaf 37246809600) (.leaf 37606579920)) (.node 38052630000 (.leaf 37945187280) (.leaf 38061583560))) (.node 38444028480 (.node 38160072720 (.leaf 38124258480) (.leaf 38410772400)) (.node 38643564960 (.leaf 38565967440) (.leaf 38876357520))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 57 11 31687175520) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 37205728560 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 57 11 31687175520) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 34852371840 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 57 11 31687175520) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 39807527760 (.node 39426594480 (.node 39208918320 (.node 39186747600 (.leaf 39087987120) .empty) (.leaf 39283744500)) (.node 39497137680 (.leaf 39474966960) (.leaf 39574735200))) (.node 40273112880 (.node 39973808160 (.leaf 39889689840) (.leaf 40011221250)) (.node 40505905440 (.leaf 40428307920) (.leaf 40738698000))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 57 11 31687175520) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 42368245920 (.node 41669868240 (.node 41204283120 (.leaf 41004746640) (.leaf 41553471960)) (.node 42135453360 (.leaf 41960858940) (.leaf 42327164880))) (.node 42728016240 (.node 42573651120 (.leaf 42534526320) (.leaf 42601038480)) (.node 43066623600 (.leaf 42800574960) (.leaf 43138252080))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 57 11 31687175520) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 40908001680 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 57 11 31687175520) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 43997793840 (.node 43532208720 (.node 43209880560 (.leaf 43183019880) (.leaf 43245694800)) (.node 43687403760 (.leaf 43565464800) (.leaf 43765001280))) (.node 44405180820 (.node 44308183920 (.leaf 44209423440) (.leaf 44330354640)) (.node 44596403280 (.leaf 44548030800) (.leaf 44618574000))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 57 11 31687175520) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 46126182960 (.node 45549744240 (.node 45011126160 (.leaf 44928964080) (.leaf 45132657570)) (.node 45860134320 (.leaf 45627341760) (.leaf 46029438000))) (.node 46674908280 (.node 46354818510 (.leaf 46325719440) (.leaf 46368045360)) (.node 46868902080 (.leaf 46791304560) (.leaf 47082295260))))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 57 11 31687175520) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 44696171520 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 57 11 31687175520) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 43174066320 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 57 11 31687175520) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 38942869680 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 57 11 31687175520) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 30961410480 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 57 11 31687175520) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 48259688400 (.node 47722474800 (.node 47655962640 (.node 47489682240 (.leaf 47256889680) .empty) (.leaf 47695087440)) (.node 47922011280 (.leaf 47849452560) (.leaf 48188059920))) (.node 48367131120 (.node 48304456200 (.leaf 48295502640) (.leaf 48331316880)) (.node 48686901120 (.leaf 48653645040) (.leaf 48808840080))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 57 11 31687175520) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 49817607840 (.node 49526617140 (.node 49429620240 (.leaf 49119230160) (.leaf 49451790960)) (.node 49717839600 (.leaf 49669467120) (.leaf 49740010320))) (.node 50254093890 (.node 50050400400 (.leaf 49934004120) (.leaf 50132562480)) (.node 50671180560 (.leaf 50379048720) (.leaf 50748778080))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 57 11 31687175520) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 48886437600 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 57 11 31687175520) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 52203731580 (.node 51476254830 (.node 51247619280 (.leaf 51150874320) (.leaf 51447155760)) (.node 51912740880 (.leaf 51489481680) (.leaf 51990338400))) (.node 52777398960 (.node 52378326000 (.leaf 52278557760) (.leaf 52611118560)) (.node 52843911120 (.leaf 52816523760) (.leaf 52970888880))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 57 11 31687175520) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 53808337440 (.node 53416938960 (.node 53345310480 (.leaf 53309496240) (.leaf 53381124720)) (.node 53452753200 (.leaf 53425892520) (.leaf 53775081360))) (.node 54551056560 (.node 54007873920 (.leaf 53930276400) (.leaf 54240666480)) (.node 54790903440 (.leaf 54648053460) (.leaf 54839275920))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 57 11 31687175520) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 53043447600 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 57 11 31687175520) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 50981570640 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 57 11 31687175520) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 56597691150 (.node 56103006960 (.node 55500485040 (.node 55171836720 (.leaf 55055440440) .empty) (.leaf 55870214400)) (.node 56369055600 (.leaf 56272310640) (.leaf 56568592080))) (.node 57111774720 (.node 56635104240 (.leaf 56610918000) (.leaf 57034177200)) (.node 57399994080 (.leaf 57325167900) (.leaf 57499762320))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 57 11 31687175520) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 58466746800 (.node 58092325200 (.node 57937960080 (.leaf 57898835280) (.leaf 57965347440)) (.node 58184446320 (.leaf 58164883920) (.leaf 58430932560))) (.node 58574189520 (.node 58538375280 (.leaf 58502561040) (.leaf 58547328840)) (.node 58929773760 (.leaf 58896517680) (.leaf 59051712720))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 57 11 31687175520) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 57732554880 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 57 11 31687175520) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 60293273040 (.node 59912339760 (.node 59769489780 (.leaf 59672492880) (.leaf 59827687920)) (.node 60060480480 (.leaf 59960712240) (.leaf 60176876760))) (.node 61490491920 (.node 60991650720 (.leaf 60621921360) (.leaf 61224443280)) (.node 61612430880 (.leaf 61573632120) (.leaf 61690028400))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 57 11 31687175520) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 62941288410 (.node 62446604220 (.node 61756540560 (.leaf 61732354320) (.leaf 62155613520)) (.node 62621198640 (.leaf 62521430400) (.leaf 62853991200))) (.node 63305882640 (.node 63213761520 (.leaf 63086783760) (.leaf 63286320240)) (.node 63588183120 (.leaf 63552368880) (.leaf 63623997360))))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 57 11 31687175520) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 61719127470 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 57 11 31687175520) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 59362102800 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 57 11 31687175520) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 54939044160 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 57 11 31687175520) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 65181916800 (.node 64890926100 (.node 64483539120 (.node 64173149040 (.leaf 63668765160) .empty) (.leaf 64793929200)) (.node 65033776080 (.leaf 64949124240) (.leaf 65082148560))) (.node 65989843920 (.node 65414709360 (.leaf 65298313080) (.leaf 65743357680)) (.node 66345879600 (.leaf 66113087040) (.leaf 66611928240))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 57 11 31687175520) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 67642866720 (.node 66877976880 (.node 66840563790 (.leaf 66811464720) (.leaf 66853790640)) (.node 67277049840 (.leaf 67144025520) (.leaf 67335247980))) (.node 68062724730 (.node 67975427520 (.leaf 67742634960) (.leaf 68053025040)) (.node 68335197840 (.leaf 68208220080) (.leaf 68407756560))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 57 11 31687175520) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 66733867200 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 57 11 31687175520) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 69294585360 (.node 68781247920 (.node 68709619440 (.leaf 68673805200) (.leaf 68745433680)) (.node 68984195280 (.leaf 68790201480) (.leaf 69139390320))) (.node 70070560560 (.node 69915365520 (.leaf 69604975440) (.leaf 70012362420)) (.node 70203584880 (.leaf 70155212400) (.leaf 70303353120))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 57 11 31687175520) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 71932901040 (.node 71234523360 (.node 70536145680 (.leaf 70493819760) (.leaf 71111280240)) (.node 71733364560 (.leaf 71467315920) (.leaf 71855303520))) (.node 72265461840 (.node 71999413200 (.leaf 71975226960) (.leaf 72049297320)) (.node 72764303040 (.leaf 72456684300) (.leaf 72864071280))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 57 11 31687175520) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 70419749400 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 57 11 31687175520) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 68427318960 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 57 11 31687175520) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 73866870000 (.node 73678845240 (.node 73329656400 (.node 73184161050 (.leaf 73174461360) .empty) (.leaf 73548755280)) (.node 73795241520 (.leaf 73759427280) (.leaf 73831055760))) (.node 74416021680 (.node 74105631600 (.leaf 73911637800) (.leaf 74260826640)) (.node 74842808040 (.leaf 74726411760) (.leaf 75036801840))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 57 11 31687175520) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 75657582000 (.node 75424789440 (.node 75276648720 (.leaf 75191996880) (.leaf 75325021200)) (.node 75591069840 (.leaf 75541185720) (.leaf 75615256080))) (.node 76854800880 (.node 76355959680 (.leaf 76232716560) (.leaf 76588752240)) (.node 77096663280 (.leaf 77054337360) (.leaf 77120849520))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 57 11 31687175520) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 75133798740 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 57 11 31687175520) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 78451092720 (.node 77885739360 (.node 77519922480 (.leaf 77386898160) (.leaf 77578120620)) (.node 78295897680 (.leaf 77985507600) (.leaf 78305597370))) (.node 78952492080 (.node 78880863600 (.leaf 78800281560) (.leaf 78916677840)) (.node 79033074120 (.leaf 78988306320) (.leaf 79227067920))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 57 11 31687175520) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 80446457520 (.node 80158238160 (.node 79537458000 (.leaf 79527758310) (.leaf 79847848080)) (.node 80313433200 (.leaf 80255235060) (.leaf 80398085040))) (.node 80736692400 (.node 80662622040 (.leaf 80546225760) (.leaf 80712506160)) (.node 81354152880 (.leaf 80779018320) (.leaf 81477396000))))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 57 11 31687175520) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 79382262960 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 57 11 31687175520) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 77170733640 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 57 11 31687175520) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 73096863840 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 57 11 31687175520) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 63659811600 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 57 11 31687175520) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 47157121440 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 57 11 31687175520) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (57 * maximumGapScale : ℕ) 21
      (11 * (maximumGapScale / 10) : ℕ) 76232716560 =
      [0, 4354590240, 5340535200, 13638905280, 15610795200, 22402860480, 23142319200, 35329694400, 35822666880, 43135092000, 43381578240, 45819053280, 52172920800, 53898324480, 53898324480, 85585500000, 87064417440, 102675212640, 104893588800, 113876642880, 115109074080] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 57 11 76232716560 = 31687175520 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 57 11 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 57 11 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 57 11 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 57 11 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 57 11 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 57 11 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 57 11 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 57 11 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 57 11 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 57 11 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 57 11 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 57 11 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 57 11 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 57 11 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 57 11 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 57 11 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 57 11 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 57 11 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 57 11 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 57 11 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 57 11 20 phases = true := by
  decide +kernel

theorem exactSample_57_11 :
    ramseyMaxGap ((57 : ℕ) : ℝ) 21 (((11 : ℕ) : ℝ)/10) =
      ((31687175520 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 57 11 (by decide) 31687175520 76232716560 phases ?_ phasesBound witnessGap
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
