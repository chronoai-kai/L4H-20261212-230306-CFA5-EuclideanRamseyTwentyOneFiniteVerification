import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 905304400 (.node 665121600 (.node 465585120 (.node 317444400 (.leaf 89535600) .empty) (.leaf 646646000)) (.node 775975200 (.leaf 673873200) (.leaf 831402000))) (.node 1745944200 (.node 1163962800 (.node 1027026000 (.leaf 931170240) .empty) (.leaf 1454953500)) (.node 1798851600 (.leaf 1784742960) (.leaf 1880247600))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 62 5 31426995600) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 3233230000 (.node 2974571600 (.node 2793510720 (.node 2417461200 (.leaf 2095133040) .empty) (.leaf 2826766800)) (.node 3103900800 (.leaf 2993047200) (.leaf 3159327600))) (.node 3782879100 (.node 3354951600 (.leaf 3259095840) (.leaf 3491888400)) (.node 4126777200 (.leaf 4073869800) (.leaf 4208173200))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 62 5 31426995600) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 1995364800 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 62 5 31426995600) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 5561155600 (.node 5302497200 (.node 5043838800 (.node 4745386800 (.leaf 4423058640) .empty) (.leaf 5154692400)) (.node 5431826400 (.leaf 5320972800) (.leaf 5487253200))) (.node 5819814000 (.node 5608184400 (.leaf 5587021440) (.leaf 5682877200)) (.node 6110804700 (.leaf 5942336400) (.leaf 6401795400))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 62 5 31426995600) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 7648898400 (.node 7189182000 (.node 6750984240 (.node 6536098800 (.leaf 6466460000) .empty) (.leaf 7073312400)) (.node 7482618000 (.leaf 7371764400) (.leaf 7630422800))) (.node 7936110000 (.node 7815178800 (.leaf 7759752000) (.leaf 7914947040)) (.node 8270262000 (.leaf 8147739600) (.leaf 8380532160))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 62 5 31426995600) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 6454702800 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 62 5 31426995600) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 4323290400 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 62 5 31426995600) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 9699690000 (.node 8864024400 (.node 8782628400 (.node 8729721000 (.leaf 8535727200) .empty) (.leaf 8794385600)) (.node 9389299920 (.leaf 9078909840) (.leaf 9517107600))) (.node 10087677600 (.node 9958348400 (.leaf 9810543600) (.leaf 9976824000)) (.node 10242872640 (.leaf 10143104400) (.leaf 10264035600))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 62 5 31426995600) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 11845033200 (.node 11122311200 (.node 10974506400 (.node 10863652800 (.leaf 10708457760) .empty) (.leaf 11110554000)) (.node 11406835440 (.leaf 11191950000) (.leaf 11717225520))) (.node 12304749600 (.node 12138469200 (.leaf 12027615600) (.leaf 12286274000)) (.node 12471030000 (.leaf 12415603200) (.leaf 12570798240))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 62 5 31426995600) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 10475665200 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 62 5 31426995600) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 13734761040 (.node 13302432000 (.node 13036383360 (.node 12982662000 (.leaf 12803590800) .empty) (.leaf 13191578400)) (.node 13519875600 (.leaf 13438479600) (.leaf 13538725200))) (.node 14466394800 (.node 14172958800 (.leaf 14045151120) (.leaf 14355541200)) (.node 14614199600 (.leaf 14484870400) (.leaf 14632675200))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 62 5 31426995600) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 15847801200 (.node 15364308960 (.node 15131516400 (.node 14919886800 (.leaf 14898723840) .empty) (.leaf 15310587600)) (.node 15630357600 (.leaf 15519504000) (.leaf 15679263600))) (.node 16683466800 (.node 16062686640 (.leaf 15866650800) (.leaf 16373076720)) (.node 16812796000 (.leaf 16794320400) (.leaf 16877460600))))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 62 5 31426995600) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 14743528800 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 62 5 31426995600) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 12591961200 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 62 5 31426995600) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 8438730300 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 62 5 31426995600) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 17847429600 (.node 17247812400 (.node 17168451300 (.node 17071454400 (.leaf 16993856880) .empty) (.leaf 17226649440)) (.node 17638513200 (.leaf 17459442000) (.leaf 17692234560))) (.node 18701002320 (.node 18175726800 (.node 18007189200 (.leaf 17958283200) .empty) (.leaf 18390612240)) (.node 19011392400 (.leaf 18729219600) (.leaf 19122246000))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 62 5 31426995600) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 20175355200 (.node 19575738000 (.node 19321782480 (.node 19270050800 (.leaf 19205386200) .empty) (.leaf 19496376900)) (.node 19966438800 (.leaf 19787367600) (.leaf 20020160160))) (.node 21028927920 (.node 20335114800 (.leaf 20286208800) (.leaf 20718537840)) (.node 21135114000 (.leaf 21057145200) (.leaf 21283891200))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 62 5 31426995600) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 19140721600 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 62 5 31426995600) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 22348085760 (.node 21824302500 (.node 21597976400 (.node 21533311800 (.leaf 21450171600) .empty) (.leaf 21649708080)) (.node 22115293200 (.leaf 21903663600) (.leaf 22294364400))) (.node 22813670880 (.node 22614134400 (.leaf 22503280800) (.leaf 22663040400)) (.node 23385070800 (.leaf 23046463440) (.leaf 23445536400))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 62 5 31426995600) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 24231589200 (.node 23977633680 (.node 23778097200 (.node 23667243600 (.leaf 23611816800) .empty) (.leaf 23861237400)) (.node 24152228100 (.leaf 24085076400) (.leaf 24169345200))) (.node 24831206400 (.node 24622290000 (.leaf 24443218800) (.leaf 24676011360)) (.node 25141596480 (.leaf 24942060000) (.leaf 25712996400))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 62 5 31426995600) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 23463039600 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 62 5 31426995600) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 21339318000 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 62 5 31426995600) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 26559514800 (.node 26305559280 (.node 26106022800 (.node 25995169200 (.leaf 25939742400) .empty) (.leaf 26189163000)) (.node 26480153700 (.leaf 26413002000) (.leaf 26497270800))) (.node 27159132000 (.node 26950215600 (.leaf 26771144400) (.leaf 27003936960)) (.node 27469522080 (.leaf 27236729520) (.leaf 27547119600))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 62 5 31426995600) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 28731502800 (.node 28323094800 (.node 28101387600 (.node 28064436400 (.leaf 28040922000) .empty) (.leaf 28267668000)) (.node 28517088600 (.leaf 28433948400) (.leaf 28633484880))) (.node 29278141200 (.node 28825196400 (.leaf 28740927600) (.leaf 29099070000)) (.node 29487057600 (.leaf 29331862560) (.leaf 29797447680))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 62 5 31426995600) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 27935107200 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 62 5 31426995600) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 30845014200 (.node 30521691200 (.node 30392362000 (.node 30368847600 (.leaf 30263032800) .empty) (.leaf 30429313200)) (.node 30651020400 (.leaf 30595593600) (.leaf 30761874000))) (.node 31153122000 (.node 31059428400 (.leaf 30961410480) (.leaf 31068853200)) (.node 31593276000 (.leaf 31426995600) (.leaf 31659788160))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 62 5 31426995600) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 32849616800 (.node 32659426800 (.node 32202970800 (.node 32125373280 (.leaf 31850254800) .empty) (.leaf 32590958400)) (.node 32720287600 (.leaf 32696773200) (.leaf 32757238800))) (.node 33172939800 (.node 32978946000 (.leaf 32923519200) (.leaf 33089799600)) (.node 33396778800 (.leaf 33289336080) (.leaf 33921201600))))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 62 5 31426995600) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 31814983200 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 62 5 31426995600) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 29875045200 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 62 5 31426995600) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 25773462000 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 62 5 31426995600) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 16942125200 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 62 5 31426995600) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 35177542400 (.node 34987352400 (.node 34530896400 (.node 34453298880 (.leaf 34178180400) .empty) (.leaf 34918884000)) (.node 35048213200 (.leaf 35024698800) (.leaf 35085164400))) (.node 35500865400 (.node 35251444800 (.node 35209874700 (.leaf 35187490800) .empty) (.leaf 35306871600)) (.node 35724704400 (.leaf 35617261680) (.leaf 36249127200))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 62 5 31426995600) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 37413090000 (.node 37246809600 (.node 36781224480 (.node 36506106000 (.leaf 36470834400) .empty) (.leaf 36858822000)) (.node 37352624400 (.leaf 37315278000) (.leaf 37376138800))) (.node 37828791000 (.node 37537800300 (.leaf 37515416400) (.leaf 37634797200)) (.node 38052630000 (.leaf 37945187280) (.leaf 38255577360))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 62 5 31426995600) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 36327891600 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 62 5 31426995600) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 39680550000 (.node 39109150080 (.node 38798760000 (.node 38655817200 (.leaf 38577052800) .empty) (.leaf 38834031600)) (.node 39574735200 (.leaf 39186747600) (.leaf 39643203600))) (.node 39865725900 (.node 39741015600 (.leaf 39704064400) (.leaf 39843342000)) (.node 40156716600 (.leaf 39962722800) (.leaf 40273112880))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 62 5 31426995600) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 41669868240 (.node 41149508400 (.node 40904978400 (.node 40868027200 (.leaf 40583502960) .empty) (.leaf 41126685600)) (.node 41437075680 (.leaf 41161957200) (.leaf 41514673200))) (.node 42171267600 (.node 42031990000 (.leaf 41902660800) (.leaf 42068941200)) (.node 42290648400 (.leaf 42193651500) (.leaf 42484642200))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 62 5 31426995600) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 40380555600 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 62 5 31426995600) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 38540101600 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 62 5 31426995600) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 44064306000 (.node 43489882800 (.node 43232904000 (.node 43195952800 (.leaf 42911428560) .empty) (.leaf 43477434000)) (.node 43842598800 (.leaf 43765001280) (.leaf 43924280400))) (.node 44396866800 (.node 44230586400 (.leaf 44101257200) (.leaf 44359915600)) (.node 44521577100 (.leaf 44499193200) (.leaf 44618574000))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 62 5 31426995600) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 46170524400 (.node 45805359600 (.node 45239354160 (.node 44971290000 (.leaf 44928964080) .empty) (.leaf 45560829600)) (.node 45860134320 (.leaf 45817808400) (.leaf 46092926880))) (.node 46429182800 (.node 46289905200 (.leaf 46252206000) (.leaf 46392231600)) (.node 46687841200 (.leaf 46558512000) (.leaf 46724792400))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 62 5 31426995600) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 44812567800 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 62 5 31426995600) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 48720157200 (.node 48133285200 (.node 47567279760 (.node 47299215600 (.leaf 47256889680) .empty) (.leaf 47877669840)) (.node 48188059920 (.leaf 48145734000) (.leaf 48617830800))) (.node 98105436000 (.node 48886437600 (.leaf 48757108400) (.leaf 98005667760)) (.node 98316057840 (.leaf 98301949200) (.leaf 98354856600))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 62 5 31426995600) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 99454154800 (.node 99269398800 (.node 99169630560 (.node 99073774800 (.leaf 98936838000) .empty) (.leaf 99195496400)) (.node 99402423120 (.leaf 99324825600) (.leaf 99426927600))) (.node 100011265200 (.node 99712813200 (.leaf 99635215680) (.leaf 99783356400)) (.node 100333593360 (.leaf 100100800800) (.leaf 100433361600))))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 62 5 31426995600) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 98645847300 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 62 5 31426995600) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 46827118800 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 62 5 31426995600) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 42601038480 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 62 5 31426995600) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 101782080400 (.node 101497556160 (.node 100682782200 (.node 100643983440 (.leaf 100629874800) .empty) (.leaf 101264763600)) (.node 101597324400 (.leaf 101523422000) (.leaf 101652751200))) (.node 102111282000 (.node 101963141280 (.leaf 101801977200) (.leaf 102040738800)) (.node 102428726400 (.leaf 102339190800) (.leaf 102661518960))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 62 5 31426995600) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 103851347600 (.node 103010707800 (.node 102957800400 (.node 102908005200 (.leaf 102761287200) .empty) (.leaf 102971909040)) (.node 103758969600 (.leaf 103592689200) (.leaf 103825481760))) (.node 104291066880 (.node 103980676800 (.leaf 103925250000) (.leaf 104129902800)) (.node 104439207600 (.leaf 104368664400) (.leaf 104667116400))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 62 5 31426995600) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 102687384800 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 62 5 31426995600) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 105610224720 (.node 105235930800 (.node 105015310400 (.node 104989444560 (.leaf 104756652000) .empty) (.leaf 105089212800)) (.node 105299834640 (.leaf 105285726000) (.leaf 105338633400))) (.node 106253175600 (.node 106086895200 (.leaf 105920614800) (.leaf 106179273200)) (.node 106457828400 (.leaf 106308602400) (.leaf 106618992480))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 62 5 31426995600) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 107563856400 (.node 107317370160 (.node 107023316400 (.node 106995042000 (.leaf 106767133200) .empty) (.leaf 107084577600)) (.node 107375568300 (.leaf 107343236000) (.leaf 107417138400))) (.node 108248540400 (.node 107666559000 (.leaf 107627760240) (.leaf 107938150320)) (.node 108507198800 (.leaf 108414820800) (.leaf 108581101200))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 62 5 31426995600) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 106696590000 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 62 5 31426995600) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 104695390800 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 62 5 31426995600) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 109994484600 (.node 109095058800 (.node 109024515600 (.node 108946918080 (.leaf 108785754000) .empty) (.leaf 109070161200)) (.node 109645295760 (.leaf 109412503200) (.leaf 109703493900))) (.node 110742746400 (.node 110576466000 (.leaf 110266075920) (.leaf 110705795200)) (.node 110909026800 (.leaf 110835124400) (.leaf 110964453600))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 62 5 31426995600) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 112594001520 (.node 111740428800 (.node 111398086800 (.node 111352441200 (.leaf 111274843680) .empty) (.leaf 111422984400)) (.node 112291779600 (.leaf 112031419500) (.leaf 112322410200))) (.node 113163050000 (.node 113033720800 (.leaf 112904391600) (.leaf 113070672000)) (.node 113292379200 (.leaf 113236952400) (.leaf 113441605200))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 62 5 31426995600) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 111113679600 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 62 5 31426995600) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 114921927120 (.node 114068354400 (.node 113750910000 (.node 113726012400 (.leaf 113680366800) .empty) (.leaf 113835561840)) (.node 114619705200 (.leaf 114359345100) (.leaf 114650335800))) (.node 115490975600 (.node 115361646400 (.leaf 115232317200) (.leaf 115398597600)) (.node 115769530800 (.leaf 115564878000) (.leaf 115930694880))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 62 5 31426995600) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 117818901200 (.node 116978261400 (.node 116396280000 (.node 116078835600 (.leaf 116053938000) .empty) (.leaf 116687270700)) (.node 117560242800 (.leaf 117249852720) (.leaf 117726523200))) (.node 118406761200 (.node 118258620480 (.leaf 118097456400) (.leaf 118336218000)) (.node 119888168400 (.leaf 118724205600) (.leaf 121052131200))))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 62 5 31426995600) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 116008292400 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 62 5 31426995600) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 113602769280 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 62 5 31426995600) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 108636528000 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 62 5 31426995600) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 100580079600 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 62 5 31426995600) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 34142908800 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 62 5 31426995600) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (62 * maximumGapScale : ℕ) 21
      (5 * (maximumGapScale / 10) : ℕ) 48886437600 =
      [0, 0, 15131516400, 15131516400, 33754921200, 33754921200, 41902660800, 41902660800, 43066623600, 43066623600, 74493619200, 74493619200, 94280986800, 94280986800, 97772875200, 97772875200, 111740428800, 111740428800, 116396280000, 131527796400, 131527796400] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 62 5 48886437600 = 31426995600 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 62 5 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 62 5 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 62 5 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 62 5 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 62 5 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 62 5 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 62 5 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 62 5 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 62 5 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 62 5 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 62 5 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 62 5 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 62 5 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 62 5 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 62 5 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 62 5 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 62 5 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 62 5 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 62 5 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 62 5 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 62 5 20 phases = true := by
  decide +kernel

theorem exactSample_62_5 :
    ramseyMaxGap ((62 : ℕ) : ℝ) 21 (((5 : ℕ) : ℝ)/10) =
      ((31426995600 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 62 5 (by decide) 31426995600 48886437600 phases ?_ phasesBound witnessGap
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
