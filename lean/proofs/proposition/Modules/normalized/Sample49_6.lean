import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 686125440 (.node 301260960 (.node 206926720 (.node 179071200 (.leaf 103463360) .empty) (.leaf 290990700)) (.node 465585120 (.leaf 310390080) (.leaf 581981400))) (.node 957036080 (.node 872972100 (.leaf 698377680) (.leaf 931170240)) (.node 1086365280 (.leaf 973496160) (.leaf 1424142720))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 49 6 25607181600) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 2578625280 (.node 2095133040 (.node 1777688640 (.leaf 1707145440) (.leaf 1862340480)) (.node 2250328080 (.leaf 2124232110) (.leaf 2327925600))) (.node 3084501420 (.node 2793510720 (.leaf 2581881120) (.leaf 2972581920)) (.node 3103900800 (.leaf 3094771680) (.leaf 3259095840))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 49 6 25607181600) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 1603682080 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 49 6 25607181600) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 3957473520 (.node 3724680960 (.node 3491888400 (.leaf 3479636160) (.leaf 3666482820)) (.node 3767006880 (.leaf 3750546800) (.leaf 3879876000))) (.node 4500656160 (.node 4397192800 (.leaf 4217653440) (.leaf 4423058640)) (.node 4655851200 (.leaf 4571199360) (.leaf 4888643760))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 49 6 25607181600) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 6052606560 (.node 5375391840 (.node 5121436320 (.leaf 5043838800) (.leaf 5372136000)) (.node 5766092640 (.leaf 5587021440) (.leaf 5897411520))) (.node 6459993540 (.node 6169002840 (.leaf 6160049280) (.leaf 6285399120)) (.node 6544057520 (.leaf 6518191680) (.leaf 6560517600))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 49 6 25607181600) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 4917742830 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 49 6 25607181600) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 3375492120 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 49 6 25607181600) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 7449361920 (.node 7216569360 (.node 7011164160 (.node 6750984240 (.leaf 6689723040) .empty) (.leaf 7190703520)) (.node 7364710080 (.leaf 7294166880) (.leaf 7397630240))) (.node 8134045920 (.node 7837349520 (.leaf 7711253550) (.leaf 7914947040)) (.node 8380532160 (.leaf 8165646720) (.leaf 8419330920))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 49 6 25607181600) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 9354028320 (.node 8962513560 (.node 8846117280 (.leaf 8690922240) (.leaf 8953560000)) (.node 9253504260 (.leaf 9078909840) (.leaf 9311702400))) (.node 9804674880 (.node 9483233760 (.leaf 9466897440) (.leaf 9544494960)) (.node 10010080080 (.leaf 9984214240) (.leaf 10087677600))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 49 6 25607181600) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 8559603360 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 49 6 25607181600) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 11212841640 (.node 10630860240 (.node 10242872640 (.leaf 10191140960) (.leaf 10504764270)) (.node 10927556640 (.leaf 10708457760) (.leaf 11174042880))) (.node 11639628000 (.node 11353114080 (.leaf 11343346560) (.leaf 11484432960)) (.node 11756024280 (.leaf 11747070720) (.leaf 11872420560))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 49 6 25607181600) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 12803590800 (.node 12338005680 (.node 12105213120 (.leaf 12047014980) (.leaf 12147539040)) (.node 12693320640 (.leaf 12570798240) (.leaf 12777724960))) (.node 13036383360 (.node 12951731520 (.leaf 12881188320) (.leaf 12984651680)) (.node 13501968480 (.leaf 13298274990) (.leaf 13631297680))))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 49 6 25607181600) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 11988816840 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 49 6 25607181600) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 10158220800 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 49 6 25607181600) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 6673386720 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 49 6 25607181600) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 14665931280 (.node 14277943680 (.node 14136857280 (.node 14006352360 (.leaf 13967553600) .empty) (.leaf 14146624800)) (.node 14540581440 (.leaf 14433138720) (.leaf 14549535000))) (.node 14934538080 (.node 14843949120 (.leaf 14840525700) (.leaf 14898723840)) (.node 15131516400 (.leaf 14941049760) (.leaf 15364308960))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 49 6 25607181600) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 16424808400 (.node 15778162400 (.node 15674699040 (.leaf 15597101520) (.leaf 15745242240)) (.node 16295479200 (.leaf 15829894080) (.leaf 16382776410))) (.node 16930368000 (.node 16761064320 (.leaf 16514578080) (.leaf 16799863080)) (.node 17071454400 (.leaf 16940135520) (.leaf 17226649440))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 49 6 25607181600) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 15486831360 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 49 6 25607181600) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 17925027120 (.node 17637459840 (.node 17459442000 (.leaf 17343045720) (.leaf 17634036420)) (.node 17728048800 (.leaf 17692234560) (.leaf 17734560480))) (.node 18468209760 (.node 18313014720 (.leaf 18157819680) (.leaf 18390612240)) (.node 18696918240 (.leaf 18571673120) (.leaf 19088989920))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 49 6 25607181600) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 20071891840 (.node 19723878720 (.node 19554575040 (.leaf 19218319120) (.leaf 19593373800)) (.node 19968428480 (.leaf 19864965120) (.leaf 20020160160))) (.node 20427547140 (.node 20136556440 (.leaf 20127602880) (.leaf 20252952720)) (.node 20485745280 (.leaf 20430970560) (.leaf 20521559520))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 49 6 25607181600) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 19176287130 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 49 6 25607181600) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 17334092160 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 49 6 25607181600) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 21553852320 (.node 21184122960 (.node 20951330400 (.leaf 20718537840) (.leaf 21106525440)) (.node 21365183840 (.leaf 21261720480) (.leaf 21490428960))) (.node 22348085760 (.node 21882500640 (.leaf 21713196960) (.leaf 21969797850)) (.node 22517389440 (.leaf 22386884520) (.leaf 22658475840))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 49 6 25607181600) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 23315070240 (.node 22930067160 (.node 22865402560 (.leaf 22813670880) (.leaf 22921113600)) (.node 23224481280 (.leaf 23221057860) (.leaf 23279256000))) (.node 23709026880 (.node 23395652280 (.leaf 23321581920) (.leaf 23512048560)) (.node 23900036160 (.leaf 23744841120) (.leaf 24055231200))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 49 6 25607181600) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 22761939200 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 49 6 25607181600) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 25180395240 (.node 24676011360 (.node 24365621280 (.leaf 24347363040) (.leaf 24506707680)) (.node 24763308570 (.leaf 24700515840) (.leaf 25141596480))) (.node 25658913280 (.node 25451986560 (.leaf 25310900160) (.leaf 25555449920)) (.node 25917571680 (.leaf 25714624320) (.leaf 26014568580))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 49 6 25607181600) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 26848741920 (.node 26502537600 (.node 26115092640 (.leaf 26108580960) (.leaf 26305559280)) (.node 26596549980 (.leaf 26538351840) (.leaf 26693546880))) (.node 27300218400 (.node 27140873760 (.leaf 26952205280) (.leaf 27159132000)) (.node 27469522080 (.leaf 27430723320) (.leaf 27494026560))))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 49 6 25607181600) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 26072766720 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 49 6 25607181600) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 24158694560 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 49 6 25607181600) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 20528071200 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 49 6 25607181600) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 13721067360 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 49 6 25607181600) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 28808079300 (.node 28263755520 (.node 28104410880 (.node 27973905960 (.leaf 27935107200) .empty) (.leaf 28245497280)) (.node 28555887360 (.leaf 28452424000) (.leaf 28711082400))) (.node 58409769600 (.node 28902091680 (.leaf 28866277440) (.leaf 29099070000)) (.node 58663725120 (.leaf 58413025440) (.leaf 58741322640))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 49 6 25607181600) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 59905285440 (.node 59213962080 (.node 59129310240 (.leaf 58896517680) (.leaf 59158409310)) (.node 59387968640 (.leaf 59284505280) (.leaf 59594895360))) (.node 60409669320 (.node 60118678620 (.leaf 60060480480) (.leaf 60293273040)) (.node 60681260640 (.leaf 60526065600) (.leaf 60690389760))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 49 6 25607181600) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 58806982080 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 49 6 25607181600) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 61206536160 (.node 60812579520 (.node 60758858160 (.leaf 60722101440) (.leaf 60784724000)) (.node 60991650720 (.leaf 60888187360) (.leaf 61203280320))) (.node 61690028400 (.node 61534833360 (.leaf 61457235840) (.leaf 61600492800)) (.node 61922820960 (.leaf 61813271520) (.leaf 61951920030))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 49 6 25607181600) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 63203180040 (.node 62698796160 (.node 62181479360 (.leaf 62078016000) (.leaf 62388406080)) (.node 63086783760 (.leaf 62853991200) (.leaf 63192598560))) (.node 63494170740 (.node 63474771360 (.leaf 63319576320) (.leaf 63483900480)) (.node 63552368880 (.leaf 63515612160) (.leaf 63578234720))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 49 6 25607181600) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 62007472800 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 49 6 25607181600) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 60700660020 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 49 6 25607181600) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 64606782240 (.node 64250746560 (.node 63996791040 (.node 63940356480 (.leaf 63785161440) .empty) (.leaf 64000046880)) (.node 64394003520 (.leaf 64328344080) (.leaf 64483539120))) (.node 64871526720 (.node 64745430750 (.leaf 64716331680) (.leaf 64800983520)) (.node 65181916800 (.leaf 64974990080) (.leaf 65453508120))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 49 6 25607181600) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 66475208800 (.node 66113087040 (.node 65986109280 (.leaf 65880294480) (.leaf 65996690760)) (.node 66287681460 (.leaf 66268282080) (.leaf 66345879600))) (.node 66790301760 (.node 66725699040 (.leaf 66578672160) (.leaf 66733867200)) (.node 67044257280 (.leaf 66793557600) (.leaf 67121854800))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 49 6 25607181600) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 65647501920 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 49 6 25607181600) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 67768500800 (.node 67538941470 (.node 67400292960 (.leaf 67277049840) (.leaf 67509842400)) (.node 67594494240 (.leaf 67581470880) (.leaf 67665037440))) (.node 68523174720 (.node 68247018840 (.leaf 67975427520) (.leaf 68441012640)) (.node 68790201480 (.leaf 68779620000) (.leaf 68906597760))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 49 6 25607181600) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 69583812480 (.node 69268719520 (.node 69081192180 (.leaf 69061792800) (.leaf 69139390320)) (.node 69519209760 (.leaf 69372182880) (.leaf 69527377920))) (.node 69915365520 (.node 69604975440 (.leaf 69587068320) (.leaf 69837768000)) (.node 70070560560 (.leaf 69981024960) (.leaf 70193803680))))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 49 6 25607181600) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 69022994040 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 49 6 25607181600) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 67187514240 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 49 6 25607181600) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 63681698080 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 49 6 25607181600) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 71544913440 (.node 70768938240 (.node 70562011520 (.node 70374981600 (.leaf 70332452190) .empty) (.leaf 70665474880)) (.node 71234523360 (.leaf 71040529560) (.leaf 71316685440))) (.node 71855303520 (.node 71583712200 (.leaf 71573130720) (.leaf 71700108480)) (.node 71932901040 (.leaf 71874702900) (.leaf 72062230240))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 49 6 25607181600) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 73096863840 (.node 72631278720 (.node 72377323200 (.leaf 72320888640) (.leaf 72398486160)) (.node 72729296640 (.leaf 72708876240) (.leaf 72774535680))) (.node 73458985600 (.node 73355522240 (.leaf 73168492320) (.leaf 73416953610)) (.node 73834040280 (.leaf 73562448960) (.leaf 74028034080))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 49 6 25607181600) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 72165693600 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 49 6 25607181600) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 74959204320 (.node 74493619200 (.node 74366641440 (.leaf 74338424160) (.leaf 74377222920)) (.node 74726411760 (.leaf 74668213620) (.leaf 74855740960))) (.node 75233077920 (.node 75170833920 (.leaf 75114399360) (.leaf 75191996880)) (.node 75502386960 (.leaf 75424789440) (.leaf 75522807360))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 49 6 25607181600) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 76821544800 (.node 76210464330 (.node 75962003040 (.leaf 75890374560) (.leaf 76149032960)) (.node 76355959680 (.leaf 76252496320) (.leaf 76627551000))) (.node 77160152160 (.node 77002605680 (.leaf 76903706880) (.leaf 77131934880)) (.node 77287129920 (.leaf 77170733640) (.leaf 77461724340))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 49 6 25607181600) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 75568046400 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 49 6 25607181600) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 74110196160 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 49 6 25607181600) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 78295897680 (.node 77964344640 (.node 77752715040 (.leaf 77649251680) (.leaf 77907910080)) (.node 78026588640 (.leaf 77985507600) (.leaf 78218300160))) (.node 78755513760 (.node 78683885280 (.leaf 78361557120) (.leaf 78732894240)) (.node 79149470400 (.leaf 79003975050) (.leaf 79421061720))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 49 6 25607181600) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 80442762400 (.node 79964244360 (.node 79925445600 (.leaf 79796116400) (.leaf 79953662880)) (.node 80313433200 (.leaf 80255235060) (.leaf 80429829480))) (.node 81089408400 (.node 80779018320 (.leaf 80546225760) (.leaf 80820099360)) (.node 81526404960 (.leaf 81477396000) (.leaf 81549024480))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 49 6 25607181600) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 79615055520 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 49 6 25607181600) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 83106943920 (.node 82589627120 (.node 82214572440 (.leaf 81942981120) (.leaf 82408566240)) (.node 82747173600 (.leaf 82718956320) (.leaf 83048745780))) (.node 83572529040 (.node 83339736480 (.leaf 83236273120) (.leaf 83443199840)) (.node 83630727180 (.leaf 83613610080) (.leaf 83882919120))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 49 6 25607181600) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 85202076960 (.node 84590996490 (.node 84342535200 (.leaf 84270906720) (.leaf 84464900520)) (.node 85008083160 (.leaf 84736491840) (.leaf 85130448480))) (.node 85842256500 (.node 85540684320 (.leaf 85512467040) (.leaf 85590064560)) (.node 86029783840 (.leaf 85900454640) (.leaf 86133247200))))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 49 6 25607181600) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 83932299360 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 49 6 25607181600) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 81797485770 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 49 6 25607181600) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 77519922480 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 49 6 25607181600) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 70303353120 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 49 6 25607181600) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 27556819290 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 49 6 25607181600) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (49 * maximumGapScale : ℕ) 21
      (6 * (maximumGapScale / 10) : ℕ) 20951330400 =
      [0, 3259095840, 3724680960, 7914947040, 10242872640, 13036383360, 38643564960, 38643564960, 40505905440, 48886437600, 52145533440, 55870214400, 56801384640, 61922820960, 66578672160, 82874151360, 85202076960, 88461172800, 91720268640, 105687822240, 107084577600] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 49 6 20951330400 = 25607181600 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 49 6 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 49 6 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 49 6 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 49 6 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 49 6 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 49 6 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 49 6 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 49 6 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 49 6 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 49 6 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 49 6 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 49 6 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 49 6 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 49 6 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 49 6 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 49 6 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 49 6 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 49 6 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 49 6 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 49 6 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 49 6 20 phases = true := by
  decide +kernel

theorem exactSample_49_6 :
    ramseyMaxGap ((49 : ℕ) : ℝ) 21 (((6 : ℕ) : ℝ)/10) =
      ((25607181600 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 49 6 (by decide) 25607181600 20951330400 phases ?_ phasesBound witnessGap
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
