{
  description = "The fastest formally verified 9x9 Sudoku solver";

  inputs.nixpkgs.url = "https://channels.nixos.org/nixpkgs-unstable/nixexprs.tar.zst";

  outputs = {
    self,
    nixpkgs,
  }: let
    inherit (nixpkgs) lib;
    systems = [
      "aarch64-darwin"
      "aarch64-linux"
      "x86_64-linux"
    ];
    eachSystem = f: lib.genAttrs systems (system: f nixpkgs.legacyPackages.${system});
  in {
    checks = eachSystem (pkgs: {
      formatting = self.formatter.${pkgs.stdenv.hostPlatform.system}.check self;
    });

    devShells = eachSystem (pkgs: {
      default = pkgs.mkShellNoCC {
        packages =
          [
            pkgs.abc-verifier
            pkgs.alive2
            pkgs.bitwuzla
            pkgs.hyperfine
            pkgs.lean4
            pkgs.llvm
            pkgs.unzip
            pkgs.yices
            pkgs.z3
            pkgs.zig
            self.formatter.${pkgs.stdenv.hostPlatform.system}
          ]
          # saw-tools also bundles cryptol; skip on platforms nixpkgs does not package.
          ++ lib.optionals (lib.meta.availableOn pkgs.stdenv.hostPlatform pkgs.saw-tools) [
            pkgs.saw-tools
          ];
      };
    });

    formatter = eachSystem (
      pkgs:
        pkgs.treefmt.withConfig {
          runtimeInputs = [
            pkgs.alejandra
            pkgs.gitMinimal
            pkgs.rumdl
            pkgs.taplo
            pkgs.zig
          ];
          settings = {
            on-unmatched = "fatal";
            excludes = [
              # Cryptol, Lean 4, SAW, benchmark shims and the banner do not have formatters.
              "*.cry"
              "*.lean"
              "*.saw"
              "banner.png"
              "bench/shims.cpp"
              ".gitignore"
              "flake.lock"
              "lean/lake-manifest.json"
            ];
            formatter.alejandra = {
              command = "alejandra";
              includes = ["*.nix"];
            };
            formatter.rumdl = {
              command = "rumdl";
              options = [
                "fmt"
                "--no-config"
                "--no-cache"
                "--config=line-length = 100"
                "--config=MD013.reflow = true"
              ];
              includes = ["*.md"];
            };
            formatter.taplo = {
              command = "taplo";
              options = ["format"];
              includes = ["*.toml"];
            };
            formatter.zig = {
              command = "zig";
              options = ["fmt"];
              includes = [
                "*.zig"
                "*.zon"
              ];
            };
          };
        }
    );
  };
}
